#include <algorithm>
#include <fstream>
// Independent exact audit of the proposed dyadic grids. Each Horner step rounds
// down in GMP; an error interval of one unit per coefficient must exclude zero.
// The Lean kernel proofs use GLZ.Dyadic.rounded_error and their own arithmetic.
#include <gmpxx.h>
#include <iostream>
#include <string>
#include <vector>
using Z = mpz_class;
using Poly = std::vector<Z>;
struct Point {
  unsigned long m, e;
};
static Poly insert(const Poly &p, int d) {
  if (p.empty())
    return {};
  Poly q(p.size() + 1);
  for (size_t j = 0; j < p.size(); ++j) {
    q[j] += (j + 1) * p[j];
    q[j + 1] += (d - static_cast<long>(j)) * p[j];
  }
  while (!q.empty() && q.back() == 0)
    q.pop_back();
  return q;
}
static Poly add(Poly p, const Poly &q) {
  if (p.size() < q.size())
    p.resize(q.size());
  for (size_t j = 0; j < q.size(); ++j)
    p[j] += q[j];
  return p;
}
static int strictSign(const Poly &scaled, Point q, bool reciprocal) {
  Z v = 0;
  for (size_t t = scaled.size(); t > 0; --t) {
    size_t j = reciprocal ? scaled.size() - t : t - 1;
    mpz_mul_ui(v.get_mpz_t(), v.get_mpz_t(), q.m);
    mpz_fdiv_q_2exp(v.get_mpz_t(), v.get_mpz_t(), q.e);
    mpz_sub(v.get_mpz_t(), scaled[j].get_mpz_t(), v.get_mpz_t());
  }
  int sign = mpz_cmp_ui(v.get_mpz_t(), scaled.size()) > 0 ? 1
             : mpz_cmp_si(v.get_mpz_t(), -static_cast<long>(scaled.size())) < 0
                 ? -1
                 : 0;
  return reciprocal && scaled.size() % 2 == 0 ? -sign : sign;
}
int main(int argc, char **argv) {
  if (argc != 2)
    return 2;
  std::ifstream f(argv[1]);
  if (!f)
    return 2;
  std::vector<Poly> row(1, Poly{Z(1)});
  long long columns = 0, changes = 0;
  Poly zero;
  for (int k = 1; k <= 398; ++k) {
    std::vector<Poly> next(k + 1);
    int low = std::max(0, 2 * k - 399);
    for (int i = low; i <= k; ++i) {
      auto &keep = i < k ? row[i] : zero;
      auto &del = i > 0 ? row[i - 1] : zero;
      next[i] = insert(add(insert(keep, 3 * k - i - 3), del), 3 * k - i - 2);
    }
    row.swap(next);
    if (k < 17)
      continue;
    int n, first;
    if (!(f >> n >> first) || k != n || first != std::max(1, low))
      return 3;
    std::vector<Point> grid;
    for (int j = 0; j < 2 * k + 1; ++j) {
      std::string s;
      f >> s;
      auto t = s.find('/');
      Point p{std::stoul(s.substr(0, t)), std::stoul(s.substr(t + 1))};
      if (t == std::string::npos || p.m == 0 || Z(p.m) >= (Z(1) << p.e))
        return 4;
      if (!grid.empty() &&
          (Z(grid.back().m) << p.e) >= (Z(p.m) << grid.back().e))
        return 4;
      grid.push_back(p);
    }
    for (int i = first; i < k; ++i) {
      std::string digits;
      f >> digits;
      Z mask(digits, 16);
      int expected = 2 * k - i - 1, last = 0, count = 0;
      Poly scaled = row[i];
      if (scaled.size() != static_cast<size_t>(expected + 1))
        return 5;
      for (auto &v : scaled)
        v <<= 64;
      for (mp_bitcnt_t j = mpz_scan1(mask.get_mpz_t(), 0); j != ~mp_bitcnt_t(0);
           j = mpz_scan1(mask.get_mpz_t(), j + 1)) {
        bool rec = j > grid.size() + 1;
        if (j > 2 * grid.size() + 1)
          return 6;
        Point q = j == 0                 ? Point{0, 0}
                  : j <= grid.size()     ? grid[j - 1]
                  : j == grid.size() + 1 ? Point{1, 0}
                                         : grid[2 * grid.size() + 1 - j];
        int current = strictSign(scaled, q, rec);
        if (!current || current == last) {
          std::cerr << "unresolved " << k << " " << i << " " << j << "\n";
          return 7;
        }
        last = current;
        ++count;
      }
      if (count != expected + 1)
        return 8;
      columns++;
      changes += count - 1;
    }
    if (k % 16 == 0 || k == 398)
      std::cout << k << " " << columns << " " << changes << std::endl;
  }
  std::string extra;
  return columns == 39481 && changes == 10525379 && !(f >> extra) ? 0 : 9;
}
