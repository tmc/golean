// layout prints the lean.h layout facts the Go object layer depends on.
#include <stddef.h>
#include <stdio.h>
#include <lean/lean.h>

int main(void) {
	lean_object o = {0};
	o.m_tag = 0xAB;
	o.m_other = 0xCD;
	unsigned char *b = (unsigned char *)&o;
	int tag = -1, other = -1;
	for (int i = 0; i < (int)sizeof o; i++) {
		if (b[i] == 0xAB) tag = i;
		if (b[i] == 0xCD) other = i;
	}
	printf("header %zu\n", sizeof(lean_object));
	printf("tag %d\n", tag);
	printf("other %d\n", other);
	printf("ctor_objs %zu\n", offsetof(lean_ctor_object, m_objs));
	printf("str_size %zu\n", offsetof(lean_string_object, m_size));
	printf("str_length %zu\n", offsetof(lean_string_object, m_length));
	printf("str_data %zu\n", offsetof(lean_string_object, m_data));
#ifdef LEAN_RC_STICKY
	printf("sticky %u\n", (unsigned)LEAN_RC_STICKY);
#else
 printf("no_sticky 1\n");
#endif
	printf("max_ctor_tag %d\n", LeanMaxCtorTag);
	printf("string_tag %d\n", LeanString);
	return 0;
}
