// Invoke the selected lean.h inline operation on an isolated object header.
// These counts avoid overflow on all three releases.
#include <lean/lean.h>
#include <stdio.h>

int main(void) {
	int counts[] = {-0x70000001, -0x70000000, -0x6fffffff, -2, -1, 0, 1, 2, 0x7ffffffe};
	for (size_t i = 0; i < sizeof(counts) / sizeof(counts[0]); i++) {
		lean_object obj = {0};
		obj.m_rc = counts[i];
		lean_inc_ref(&obj);
		printf("%d %d\n", counts[i], obj.m_rc);
	}
	return 0;
}
