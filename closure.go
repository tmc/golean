package lean

import (
	"errors"
	"fmt"
	"math"
	"runtime"
	"strings"
	"sync"
	"sync/atomic"
	"unsafe"

	"github.com/ebitengine/purego"
	"github.com/tmc/golean/liblean"
)

// ErrClosureClosed is returned when calling a Closure after Close.
var ErrClosureClosed = errors.New("lean: closure is closed")

// ErrCallbackClosed is returned when accessing a Callback after Close.
var ErrCallbackClosed = errors.New("lean: callback is closed")

// Closure wraps a Lean closure object for concurrency-safe invocation from Go.
type Closure struct {
	mu       sync.RWMutex
	obj      Object
	arity    uint32
	numFixed uint32
	closed   bool
}

// WrapClosure borrows o, marks it thread-safe for atomic reference counting,
// and retains a reference released by Close. The caller keeps its own
// reference to o. On error, o is not modified.
func WrapClosure(o Object) (*Closure, error) {
	if o == 0 {
		return nil, errors.New("lean: cannot wrap nil closure")
	}
	if IsScalar(o) {
		return nil, errors.New("lean: cannot wrap scalar as closure")
	}
	if tag := Tag(o); tag != TagClosure {
		return nil, fmt.Errorf("lean: object tag %d is not a closure", tag)
	}
	if err := liblean.MarkMt(o); err != nil {
		return nil, fmt.Errorf("lean: mark closure mt: %w", err)
	}
	Inc(o)
	return &Closure{
		obj:      o,
		arity:    liblean.ClosureArity(o),
		numFixed: liblean.ClosureNumFixed(o),
	}, nil
}

// Arity returns the total arity of the underlying Lean closure.
func (c *Closure) Arity() uint32 {
	if c == nil {
		return 0
	}
	return c.arity
}

// NumFixed returns the number of captured arguments already fixed in the closure.
func (c *Closure) NumFixed() uint32 {
	if c == nil {
		return 0
	}
	return c.numFixed
}

// Call invokes the closure with args, consuming args on invocation and
// returning an owned Object result. If validation fails (such as len(args) == 0,
// a nil argument, or a closed closure), args are not consumed and the caller
// retains ownership.
func (c *Closure) Call(args ...Object) (Object, error) {
	if len(args) == 0 {
		return 0, errors.New("lean: closure call requires at least one argument")
	}
	if uint64(len(args)) > math.MaxUint32 {
		return 0, errors.New("lean: too many closure arguments")
	}
	for i, a := range args {
		if a == 0 {
			return 0, fmt.Errorf("lean: closure argument %d is nil", i)
		}
	}
	if c == nil {
		return 0, ErrClosureClosed
	}

	c.mu.RLock()
	if c.closed || c.obj == 0 {
		c.mu.RUnlock()
		return 0, ErrClosureClosed
	}
	obj := c.obj
	Inc(obj)
	c.mu.RUnlock()

	var (
		res Object
		err error
	)
	switch len(args) {
	case 1:
		res, err = liblean.Apply1(obj, args[0])
	case 2:
		res, err = liblean.Apply2(obj, args[0], args[1])
	case 3:
		res, err = liblean.Apply3(obj, args[0], args[1], args[2])
	case 4:
		res, err = liblean.Apply4(obj, args[0], args[1], args[2], args[3])
	case 5:
		res, err = liblean.Apply5(obj, args[0], args[1], args[2], args[3], args[4])
	case 6:
		res, err = liblean.Apply6(obj, args[0], args[1], args[2], args[3], args[4], args[5])
	case 7:
		res, err = liblean.Apply7(obj, args[0], args[1], args[2], args[3], args[4], args[5], args[6])
	case 8:
		res, err = liblean.Apply8(obj, args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7])
	case 9:
		res, err = liblean.Apply9(obj, args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7], args[8])
	case 10:
		res, err = liblean.Apply10(obj, args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7], args[8], args[9])
	case 11:
		res, err = liblean.Apply11(obj, args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7], args[8], args[9], args[10])
	case 12:
		res, err = liblean.Apply12(obj, args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7], args[8], args[9], args[10], args[11])
	case 13:
		res, err = liblean.Apply13(obj, args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7], args[8], args[9], args[10], args[11], args[12])
	case 14:
		res, err = liblean.Apply14(obj, args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7], args[8], args[9], args[10], args[11], args[12], args[13])
	case 15:
		res, err = liblean.Apply15(obj, args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7], args[8], args[9], args[10], args[11], args[12], args[13], args[14])
	case 16:
		res, err = liblean.Apply16(obj, args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7], args[8], args[9], args[10], args[11], args[12], args[13], args[14], args[15])
	default:
		res, err = liblean.ApplyN(obj, uint32(len(args)), unsafe.Pointer(&args[0]))
		runtime.KeepAlive(args)
	}
	if err != nil {
		Dec(obj)
		return 0, err
	}
	return res, nil
}

// Close releases the reference retained by WrapClosure. Close is idempotent.
func (c *Closure) Close() error {
	if c == nil {
		return nil
	}
	c.mu.Lock()
	if c.closed {
		c.mu.Unlock()
		return nil
	}
	c.closed = true
	obj := c.obj
	c.obj = 0
	c.mu.Unlock()

	if obj != 0 {
		Dec(obj)
	}
	return nil
}

const maxCallbackArity = 8

type callbackKind uint8

const (
	callbackPure callbackKind = iota
	callbackIO
	callbackExcept
)

var (
	trampolinesOnce sync.Once
	trampolines     [maxCallbackArity + 1]unsafe.Pointer

	nextCallbackSeq atomic.Uint64
	cbRegistry      = struct {
		mu sync.RWMutex
		m  map[uint64]*Callback
	}{
		m: make(map[uint64]*Callback),
	}
)

func callbackFnPtr(addr uintptr) unsafe.Pointer {
	// purego.NewCallback returns a static C code address outside the Go heap.
	return *(*unsafe.Pointer)(unsafe.Pointer(&addr))
}

func initTrampolines() {
	trampolines[1] = callbackFnPtr(purego.NewCallback(func(idBox, a1 Object) Object {
		return dispatchCallback(idBox, [maxCallbackArity]Object{a1}, 1)
	}))
	trampolines[2] = callbackFnPtr(purego.NewCallback(func(idBox, a1, a2 Object) Object {
		return dispatchCallback(idBox, [maxCallbackArity]Object{a1, a2}, 2)
	}))
	trampolines[3] = callbackFnPtr(purego.NewCallback(func(idBox, a1, a2, a3 Object) Object {
		return dispatchCallback(idBox, [maxCallbackArity]Object{a1, a2, a3}, 3)
	}))
	trampolines[4] = callbackFnPtr(purego.NewCallback(func(idBox, a1, a2, a3, a4 Object) Object {
		return dispatchCallback(idBox, [maxCallbackArity]Object{a1, a2, a3, a4}, 4)
	}))
	trampolines[5] = callbackFnPtr(purego.NewCallback(func(idBox, a1, a2, a3, a4, a5 Object) Object {
		return dispatchCallback(idBox, [maxCallbackArity]Object{a1, a2, a3, a4, a5}, 5)
	}))
	trampolines[6] = callbackFnPtr(purego.NewCallback(func(idBox, a1, a2, a3, a4, a5, a6 Object) Object {
		return dispatchCallback(idBox, [maxCallbackArity]Object{a1, a2, a3, a4, a5, a6}, 6)
	}))
	trampolines[7] = callbackFnPtr(purego.NewCallback(func(idBox, a1, a2, a3, a4, a5, a6, a7 Object) Object {
		return dispatchCallback(idBox, [maxCallbackArity]Object{a1, a2, a3, a4, a5, a6, a7}, 7)
	}))
	trampolines[8] = callbackFnPtr(purego.NewCallback(func(idBox, a1, a2, a3, a4, a5, a6, a7, a8 Object) Object {
		return dispatchCallback(idBox, [maxCallbackArity]Object{a1, a2, a3, a4, a5, a6, a7, a8}, 8)
	}))
}

// Callback exposes a Go function to Lean as a Lean closure backed by a fixed
// static trampoline pool. Call Closure to obtain an owned Lean closure object
// and Close to revoke the callback and release Go's reference.
type Callback struct {
	mu     sync.RWMutex
	id     uint64
	kind   callbackKind
	arity  int // Lean closure arity (1..8)
	fn     func(args ...Object) (Object, error)
	obj    Object
	closed bool

	errMu sync.Mutex
	err   error
}

// NewCallback creates a pure Lean closure callback of the given arity (1..8).
//
// Arguments passed to fn are borrowed for the duration of the call; the
// trampoline releases all incoming arguments with Dec after fn returns or
// panics. If fn returns or retains an argument, it must call Inc on it first.
// Returned Objects must be owned by the caller (never raw 0).
func NewCallback(fn func(args ...Object) (Object, error), arity int) (*Callback, error) {
	if arity < 1 || arity > maxCallbackArity {
		return nil, fmt.Errorf("lean: callback arity %d out of range [1, %d]", arity, maxCallbackArity)
	}
	return newCallback(fn, arity, callbackPure)
}

// NewIOCallback creates an IO callback accepting arity user arguments (0..7).
// Lean's implicit IO.RealWorld argument is handled automatically, so fn receives
// only the user arguments. Non-nil Go errors and recovered panics are returned
// to Lean as IO.Error.userError results.
func NewIOCallback(fn func(args ...Object) (Object, error), arity int) (*Callback, error) {
	if arity < 0 || arity > maxCallbackArity-1 {
		return nil, fmt.Errorf("lean: IO callback arity %d out of range [0, %d]", arity, maxCallbackArity-1)
	}
	return newCallback(fn, arity+1, callbackIO)
}

// NewExceptCallback creates an Except String callback accepting arity arguments
// (1..8). Non-nil Go errors and recovered panics are returned to Lean as
// Except.error String values.
func NewExceptCallback(fn func(args ...Object) (Object, error), arity int) (*Callback, error) {
	if arity < 1 || arity > maxCallbackArity {
		return nil, fmt.Errorf("lean: Except callback arity %d out of range [1, %d]", arity, maxCallbackArity)
	}
	return newCallback(fn, arity, callbackExcept)
}

func newCallback(fn func(args ...Object) (Object, error), leanArity int, kind callbackKind) (*Callback, error) {
	if fn == nil {
		return nil, errors.New("lean: nil callback function")
	}
	trampolinesOnce.Do(initTrampolines)

	seq := nextCallbackSeq.Add(1)
	id := (seq << 2) | uint64(kind)
	cb := &Callback{
		id:    id,
		kind:  kind,
		arity: leanArity,
		fn:    fn,
	}

	cbRegistry.mu.Lock()
	cbRegistry.m[id] = cb
	cbRegistry.mu.Unlock()

	c, err := liblean.AllocClosure(trampolines[leanArity], uint32(leanArity+1), 1)
	if err != nil {
		cbRegistry.mu.Lock()
		delete(cbRegistry.m, id)
		cbRegistry.mu.Unlock()
		return nil, fmt.Errorf("lean: allocate callback closure: %w", err)
	}
	liblean.ClosureSet(c, 0, Box(id))
	if err := liblean.MarkMt(c); err != nil {
		Dec(c)
		cbRegistry.mu.Lock()
		delete(cbRegistry.m, id)
		cbRegistry.mu.Unlock()
		return nil, fmt.Errorf("lean: mark callback mt: %w", err)
	}
	cb.obj = c
	return cb, nil
}

// Closure returns an owned reference to the Lean closure for this callback.
// The caller must transfer it to Lean or release it with Dec.
func (cb *Callback) Closure() (Object, error) {
	if cb == nil {
		return 0, ErrCallbackClosed
	}
	cb.mu.RLock()
	defer cb.mu.RUnlock()
	if cb.closed || cb.obj == 0 {
		return 0, ErrCallbackClosed
	}
	Inc(cb.obj)
	return cb.obj, nil
}

// Err returns the most recent panic or pure-callback error observed by this
// callback, if any.
func (cb *Callback) Err() error {
	if cb == nil {
		return nil
	}
	cb.errMu.Lock()
	defer cb.errMu.Unlock()
	return cb.err
}

func (cb *Callback) recordErr(err error) {
	if err == nil {
		return
	}
	cb.errMu.Lock()
	cb.err = err
	cb.errMu.Unlock()
}

// Close revokes the callback so future Lean invocations fail safely without
// invoking fn, and releases Go's reference to the closure. Close is idempotent.
func (cb *Callback) Close() error {
	if cb == nil {
		return nil
	}
	cb.mu.Lock()
	if cb.closed {
		cb.mu.Unlock()
		return nil
	}
	cb.closed = true
	id := cb.id
	obj := cb.obj
	cb.obj = 0
	cb.mu.Unlock()

	cbRegistry.mu.Lock()
	delete(cbRegistry.m, id)
	cbRegistry.mu.Unlock()

	if obj != 0 {
		Dec(obj)
	}
	return nil
}

func dispatchCallback(idBox Object, raw [maxCallbackArity]Object, n int) (out Object) {
	args := raw[:n]
	defer func() {
		for _, a := range args {
			if a != 0 {
				Dec(a)
			}
		}
	}()

	id := Unbox(idBox)
	kind := callbackKind(id & 3)

	cbRegistry.mu.RLock()
	cb := cbRegistry.m[id]
	cbRegistry.mu.RUnlock()

	if cb == nil {
		return fallbackError(kind, ErrCallbackClosed.Error())
	}

	cb.mu.RLock()
	closed := cb.closed
	fn := cb.fn
	cb.mu.RUnlock()

	if closed || fn == nil {
		return fallbackError(kind, ErrCallbackClosed.Error())
	}

	userArgs := args
	if kind == callbackIO && len(userArgs) > 0 {
		// Lean passes IO.RealWorld (Box(0)) as the final argument.
		userArgs = args[:len(args)-1]
	}

	var (
		res Object
		err error
	)
	func() {
		defer func() {
			if r := recover(); r != nil {
				if e, ok := r.(error); ok {
					err = fmt.Errorf("lean: callback panic: %w", e)
				} else {
					err = fmt.Errorf("lean: callback panic: %v", r)
				}
				cb.recordErr(err)
			}
		}()
		res, err = fn(userArgs...)
	}()

	if err != nil {
		if res != 0 {
			Dec(res)
		}
		if kind == callbackPure {
			cb.recordErr(err)
		}
		return fallbackError(kind, err.Error())
	}

	if res == 0 {
		res = Box(0)
	}
	switch kind {
	case callbackIO:
		return mkIOResultOk(res)
	case callbackExcept:
		return mkExceptOk(res)
	default:
		return res
	}
}

func fallbackError(kind callbackKind, msg string) Object {
	switch kind {
	case callbackIO:
		return mkIOResultError(msg)
	case callbackExcept:
		return mkExceptError(msg)
	default:
		return Box(0)
	}
}

func safeLeanString(s string) (Object, error) {
	return NewString(strings.ToValidUTF8(s, "\ufffd"))
}

func mkIOResultOk(val Object) Object {
	r, err := liblean.AllocCtor(0, 1, 0)
	if err != nil {
		Dec(val)
		return Box(0)
	}
	liblean.CtorSet(r, 0, val)
	return r
}

func mkIOResultError(msg string) Object {
	s, err := safeLeanString(msg)
	if err != nil {
		return Box(0)
	}
	ioErr, err := liblean.MkIoUserError(s)
	if err != nil {
		Dec(s)
		return Box(0)
	}
	r, err := liblean.AllocCtor(1, 1, 0)
	if err != nil {
		Dec(ioErr)
		return Box(0)
	}
	liblean.CtorSet(r, 0, ioErr)
	return r
}

func mkExceptOk(val Object) Object {
	r, err := liblean.AllocCtor(1, 1, 0)
	if err != nil {
		Dec(val)
		return Box(0)
	}
	liblean.CtorSet(r, 0, val)
	return r
}

func mkExceptError(msg string) Object {
	s, err := safeLeanString(msg)
	if err != nil {
		return Box(0)
	}
	r, err := liblean.AllocCtor(0, 1, 0)
	if err != nil {
		Dec(s)
		return Box(0)
	}
	liblean.CtorSet(r, 0, s)
	return r
}
