// VP-L2 C++ reference: std::map<uint64_t,uint64_t>, same keys (splitmix64 >> 2, seeds 42 / 4242) and phases as rb-bench.
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <vector>
static uint64_t splitmix(uint64_t &s) {
  s += 0x9E3779B97F4A7C15ULL; uint64_t z = s;
  z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
  z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
  return z ^ (z >> 31);
}
static std::vector<uint64_t> gen(size_t n, uint64_t seed, uint64_t md) {
  std::vector<uint64_t> a; a.reserve(n); uint64_t s = seed;
  for (size_t i = 0; i < n; i++) { uint64_t k = splitmix(s) >> 2; a.push_back(md ? k % md : k); }
  return a;
}
static int64_t now() { return std::chrono::duration_cast<std::chrono::nanoseconds>(std::chrono::steady_clock::now().time_since_epoch()).count(); }
int main(int argc, char **argv) {
  if (argc != 2 && argc != 3) { fprintf(stderr, "usage: map_bench N [key-modulus]\n"); return 2; }
  size_t n = strtoull(argv[1], nullptr, 10);
  uint64_t md = argc == 3 ? strtoull(argv[2], nullptr, 10) : 0;
  auto keys = gen(n, 42, md), miss = gen(n, 4242, md);
  int64_t t0 = now();
  std::map<uint64_t, uint64_t> m;
  for (size_t i = 0; i < n; i++) m[keys[i]] = i;          // insert or overwrite, like VRB.insert
  int64_t t1 = now();
  unsigned __int128 sum = 0; uint64_t hits = 0;
  for (size_t i = 0; i < n; i++) { auto it = m.find(keys[i]); if (it != m.end()) { sum += it->second; hits++; } }
  int64_t t2 = now();
  uint64_t mh = 0;
  for (size_t i = 0; i < n; i++) if (m.find(miss[i]) != m.end()) mh++;
  int64_t t3 = now();
  printf("impl=cpp-std-map n=%zu size=%zu hits=%llu sum=%llu misshits=%llu insert_ns=%lld lookup_ns=%lld miss_ns=%lld\n",
         n, m.size(), (unsigned long long)hits, (unsigned long long)sum, (unsigned long long)mh,
         (long long)(t1 - t0), (long long)(t2 - t1), (long long)(t3 - t2));
  return 0;
}
