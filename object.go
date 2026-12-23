package lean

import (
	"errors"
	"sync/atomic"
	"unicode/utf8"
	"unsafe"

	"github.com/tmc/golean/liblean"
)

// Object is a reference to a Lean object: a pointer into the Lean heap, or
// a boxed scalar. See [liblean.Object].
type Object = liblean.Object

// Object tags, from lean.h. A constructor object's tag is its constructor
// index, at most MaxCtorTag.
const (
	MaxCtorTag      = 243
	TagPromise      = 244
	TagClosure      = 245
	TagArray        = 246
	TagStructArray  = 247
	TagScalarArray  = 248
	TagString       = 249
	TagMPZ          = 250
	TagThunk        = 251
	TagTask         = 252
	TagRef          = 253
	TagExternal     = 254
	TagReserved     = 255
	rcSticky        = 0x90000000 // LEAN_RC_STICKY, INT_MIN + 0x10000000, read as unsigned
	headerSize      = 8          // sizeof(lean_object)
	offsetTag       = 7          // m_tag, the top byte of the header
	offsetOther     = 6          // m_other, the field count of a constructor
	offsetStrSize   = 8
	offsetStrLength = 24
	offsetStrData   = 32
)

// Box returns n as a boxed scalar, as lean_box does. Lean boxes values
// below 2^63; n must be at most 1<<63-1.
func Box(n uint64) Object {
	return Object(n<<1 | 1)
}

// Unbox returns the value of a boxed scalar, as lean_unbox does.
func Unbox(o Object) uint64 {
	return uint64(o) >> 1
}

// IsScalar reports whether o is a boxed scalar rather than a heap object.
func IsScalar(o Object) bool {
	return o&1 == 1
}

// ptr returns the address of a heap object. The conversion is valid
// because Lean objects live outside the Go heap and never move; it
// reinterprets the bits rather than converting so that vet's unsafeptr
// check, which is about Go heap pointers, does not apply.
func ptr(o Object) unsafe.Pointer {
	return *(*unsafe.Pointer)(unsafe.Pointer(&o))
}

func rc(o Object) *int32 {
	return (*int32)(ptr(o))
}

// Tag returns the tag of a heap object: its constructor index, or one of
// the Tag constants. For a boxed scalar it returns the unboxed value, as
// lean_obj_tag does.
func Tag(o Object) uint32 {
	if IsScalar(o) {
		return uint32(Unbox(o))
	}
	return uint32(*(*uint8)(unsafe.Add(ptr(o), offsetTag)))
}

// Field returns field i of constructor object o, borrowed from o, as
// lean_ctor_get does. It panics if i is out of range.
func Field(o Object, i int) Object {
	if IsScalar(o) || Tag(o) > MaxCtorTag {
		panic("lean: Field of a non-constructor object")
	}
	if n := int(*(*uint8)(unsafe.Add(ptr(o), offsetOther))); i < 0 || i >= n {
		panic("lean: Field index out of range")
	}
	return *(*Object)(unsafe.Add(ptr(o), headerSize+8*i))
}

// Inc adds a reference to o, as lean_inc does.
//
// A single-threaded object's count is adjusted without synchronization, as
// in C: the caller must not share such an object between goroutines
// without synchronizing, just as Lean code may not share it between
// threads without marking it.
func Inc(o Object) {
	if IsScalar(o) {
		return
	}
	p := rc(o)
	switch r := *p; {
	case r > 0:
		*p = int32(uint32(r) + 1)
	case r < 0 && (liblean.LegacyCounter || uint32(r) > rcSticky):
		atomic.AddInt32(p, -1) // thread-shared counts are negative
	}
}

// Dec releases a reference to o, as lean_dec does, freeing o when it was
// the last.
func Dec(o Object) {
	if IsScalar(o) {
		return
	}
	p := rc(o)
	switch r := *p; {
	case r > 1:
		*p = r - 1
	case r != 0:
		_ = liblean.DecRefCold(o)
	}
}

// NewString returns a new Lean String holding s, owned by the caller.
// It reports an error if s is not valid UTF-8.
func NewString(s string) (Object, error) {
	if !utf8.ValidString(s) {
		return 0, errors.New("lean: string is not valid UTF-8")
	}
	b := append([]byte(s), 0)
	return liblean.MkStringUnchecked(&b[0], uint(len(s)), uint(utf8.RuneCountInString(s)))
}

// String returns the contents of the Lean String o, which it borrows.
func String(o Object) string {
	if IsScalar(o) || Tag(o) != TagString {
		panic("lean: String of a non-string object")
	}
	size := *(*uint64)(unsafe.Add(ptr(o), offsetStrSize)) // includes the NUL
	return string(unsafe.Slice((*byte)(unsafe.Add(ptr(o), offsetStrData)), size-1))
}
