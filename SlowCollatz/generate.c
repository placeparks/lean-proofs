/* Candidate generator only. The Python verifier does not call this recurrence. */
typedef short value_t;
typedef int potential_t;
_Static_assert(sizeof(short) == 2 && sizeof(int) == 4, "need 16/32 bit types");

static inline int lower(int a, int b) { return a < b ? a : b; }
static inline int higher(int a, int b) { return a > b ? a : b; }

static inline int lift_min(const value_t *v, int a, int m) {
    return lower(v[a], lower(v[a + m], v[a + 2*m]));
}

/* Work in triples of consecutive states i, representing x = 3i+2.
   The caller bounds all 16-bit iterates by steps * max(2p,q-p).
   Write disjoint slices of next and potential, reading only old. */
#ifdef _WIN32
__declspec(dllexport)
#endif
void advance(int m, int lo, int hi, int p, int q, int scale, int sign, int j,
             const value_t *restrict old, value_t *restrict next,
             potential_t *restrict potential) {
    const int n = 3*m;
    for (int t = lo; t < hi; ++t) {
        int i = 3*t;
        int a = (4*i + 2) % n;
        int b = a + 4;
        if (b >= n) b -= n;
        int c = b + 4;
        if (c >= n) c -= n;
        int odd0 = lift_min(old, (4*t) % m, m) + q - 2*p;
        int odd2 = lift_min(old, (2*t + 1) % m, m) + q - p;
        next[i]   = higher(old[a] - 2*p, odd0);
        next[i+1] = old[b] - 2*p;
        next[i+2] = higher(old[c] - 2*p, odd2);
        if (j >= 0) {
            for (int z = i; z < i + 3; ++z) {
                int value = scale * next[z] - sign * j;
                if (sign > 0) potential[z] = higher(potential[z], value);
                else          potential[z] = lower(potential[z], value);
            }
        }
    }
}
