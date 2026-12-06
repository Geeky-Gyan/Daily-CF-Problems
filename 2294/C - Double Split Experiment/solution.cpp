#include<bits/stdc++.h>
#include <ext/pb_ds/assoc_container.hpp>
#include <ext/pb_ds/tree_policy.hpp>
using namespace std;
using namespace __gnu_pbds;
 
// ======================= PBDS & HASHING =======================
template <typename T>
using ordered_set = tree<T, null_type, less<T>, rb_tree_tag, tree_order_statistics_node_update>;
template <typename T>
using ordered_multiset = tree<T, null_type, less_equal<T>, rb_tree_tag, tree_order_statistics_node_update>;
 
struct custom_hash {
    static uint64_t splitmix64(uint64_t x) {
        x += 0x9e3779b97f4a7c15;
        x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9;
        x = (x ^ (x >> 27)) * 0x94d049bb133111eb;
        return x ^ (x >> 31);
    }
    size_t operator()(uint64_t x) const {
        static const uint64_t FIXED_RANDOM = chrono::steady_clock::now().time_since_epoch().count();
        return splitmix64(x + FIXED_RANDOM);
    }
};
 
template<typename K, typename V>
using fast_map = gp_hash_table<K, V, custom_hash>;
 
template<typename K>
using fast_set = gp_hash_table<K, null_type, custom_hash>;
 
mt19937_64 rng(chrono::steady_clock::now().time_since_epoch().count()); 
// Note: To randomly shuffle a vector, use: shuffle(all(vec), rng);
 
uint64_t get_hash(long long x) {
    static fast_map<long long, uint64_t> zobrist_map;
    if (zobrist_map.find(x) == zobrist_map.end()) {
        zobrist_map[x] = rng();
    }
    return zobrist_map[x];
}
 
// ======================= I/O OVERLOADS =======================
namespace io {
    template <typename T, typename F> istream &operator>>(istream &cin, pair<T, F> &pr) { cin >> pr.first >> pr.second; return cin; }
    template <typename T, typename F> ostream &operator<<(ostream &cout, pair<T, F> &pr) { cout << pr.first << ' ' << pr.second; return cout; }
    template <typename T> istream &operator>>(istream &cin, vector<T> &vec) { for (T &i : vec) cin >> i; return cin; }
    template <typename T> ostream &operator<<(ostream &cout, vector<T> vec) { for (T i : vec) cout << i << ' '; return cout; }
}
using namespace io;
 
// ======================= MACROS & TYPEDEFS =======================
using ll = long long;
#define fast_io ios_base::sync_with_stdio(false); cin.tie(NULL);
#define f first
#define sc second
#define rep(i,a,n) for(long long int i = (a); i <= (n); ++i)
#define repI(i,a,n) for(int i = (a); i <= (n); ++i)
#define repD(i,a,n) for(long long int i = (a); i >= (n); --i)
#define repDI(i,a,n) for(int i = (a); i >= (n); --i)
#define nxt cout<<endl;
#define all(c) (c).begin(), (c).end()
#define pb push_back
#define rall(x) (x).rbegin(), (x).rend()
#define INF (ll)1e18
#define inp(a) for (int i = 0; i < a.size(); i++) cin >> a[i]
#define out(a)  for (int i = 0; i < a.size(); i++) cout << a[i]<< " "
 
typedef pair<int, int> pi;
typedef pair<ll,ll> pl;
typedef vector<long long int> vll;
typedef vector<int> vi;
typedef vector<pi> vpi;
typedef vector<pl> vpl;
 
const int MOD1 = 1e9+7;
const int MOD2 = 998244353;
 
// ======================= DEBUGGING =======================
void __print(int x) { cout << x; }
void __print(long x) { cout << x; }
void __print(long long x) { cout << x; }
void __print(unsigned x) { cout << x; }
void __print(unsigned long x) { cout << x; }
void __print(unsigned long long x) { cout << x; }
void __print(float x) { cout << x; }
void __print(double x) { cout << x; }
void __print(long double x) { cout << x; }
void __print(char x) { cout << '"' << x << '"'; }
void __print(const char *x) { cout << '"' << x << '"'; }
void __print(const string &x) { cout << '"' << x << '"'; }
void __print(bool x) { cout << (x ? "true" : "false"); }
 
template<typename T, typename V>
void __print(const pair<T, V> &x) { cout << '{'; __print(x.first); cout << ','; __print(x.second); cout << '}'; }
 
template<typename T>
void __print(const T &x) {
    int f = 0;
    cout << '{';
    for (auto &i: x) {
        if (f++) cout << ", ";
        __print(i);
    }
    cout << "}";
}
 
void _print() { cout << "]
"; }
template <typename T, typename... V>
void _print(T t, V... v) {
    __print(t);
    if (sizeof...(v)) cout << ", ";
    _print(v...);
}
 
#ifndef ONLINE_JUDGE
#define debug(...) cout << "[" << #__VA_ARGS__ << "] = ["; _print(__VA_ARGS__)
#else
#define debug(...)
#endif
 
// ======================= MATH & UTILS =======================
long long binpow(long long a, long long b, long long m) {
    a %= m; 
    long long res = 1;
    while (b > 0) {
        if (b & 1) res = (res * a) % m;
        a = (a * a) % m;
        b >>= 1;
    }
    return res;
}
 
// Struct to handle nCr modulo queries in O(1) time
struct Combinatorics {
    int n, mod;
    vector<long long> fact, invFact;
 
    // Initializes factorials and inverse factorials up to 'max_n' in O(N)
    Combinatorics(int max_n, int m) : n(max_n), mod(m), fact(max_n + 1), invFact(max_n + 1) {
        fact[0] = 1;
        invFact[0] = 1;
        for (int i = 1; i <= n; i++) {
            fact[i] = (fact[i - 1] * i) % mod;
        }
        // Fermat's Little Theorem: a^-1 % m = a^(m-2) % m
        invFact[n] = binpow(fact[n], mod - 2, mod);
        for (int i = n - 1; i >= 1; i--) {
            invFact[i] = (invFact[i + 1] * (i + 1)) % mod;
        }
    }
 
    // Returns nCr % mod in O(1)
    long long nCr(int n, int r) {
        if (r < 0 || r > n) return 0;
        return fact[n] * invFact[r] % mod * invFact[n - r] % mod;
    }
    
    // Returns nPr % mod in O(1)
    long long nPr(int n, int r) {
        if (r < 0 || r > n) return 0;
        return fact[n] * invFact[n - r] % mod;
    }
};
 
vector<bool> is_prime;
vector<int> primes;
 
void sieve(int n) {
    is_prime.assign(n + 1, true);
    is_prime[0] = is_prime[1] = false; 
    for (int i = 2; i * i <= n; i++) {
        if (is_prime[i]) {
            for (int j = i * i; j <= n; j += i) {
                is_prime[j] = false;
            }
        }
    }
    primes.clear(); 
    for (int i = 2; i <= n; i++) {
        if (is_prime[i]) primes.push_back(i);
    }
}
 
// ======================= DATA STRUCTURES =======================
 
// 1-Indexed Fenwick Tree (Binary Indexed Tree)
template <typename T>
struct Fenwick {
    int n;
    vector<T> tree;
    Fenwick(int n) : n(n), tree(n + 1, 0) {}
    
    void add(int i, T delta) { 
        for (; i <= n; i += i & -i) tree[i] += delta;
    }
    
    T query(int i) { 
        T sum = 0;
        for (; i > 0; i -= i & -i) sum += tree[i];
        return sum;
    }
    
    T query(int l, int r) { 
        return query(r) - query(l - 1);
    }
};
 
// 0-Indexed Point-Update Segment Tree
template<typename T>
struct SegTree {
    int n;
    vector<T> tree;
    T neutral = 0; // Identity element (e.g., 0 for sum, INF for min)
    
    T merge(T a, T b) {
        return a + b; // Change operation here
    }
 
    SegTree(int n) : n(n), tree(4 * n, neutral) {}
 
    void build(int node, int start, int end, const vector<T>& arr) {
        if (start == end) {
            tree[node] = arr[start];
            return;
        }
        int mid = (start + end) / 2;
        build(2 * node, start, mid, arr);
        build(2 * node + 1, mid + 1, end, arr);
        tree[node] = merge(tree[2 * node], tree[2 * node + 1]);
    }
 
    void update(int node, int start, int end, int idx, T val) {
        if (start == end) {
            tree[node] = val; 
            return;
        }
        int mid = (start + end) / 2;
        if (idx <= mid) update(2 * node, start, mid, idx, val);
        else update(2 * node + 1, mid + 1, end, idx, val);
        tree[node] = merge(tree[2 * node], tree[2 * node + 1]);
    }
 
    T query(int node, int start, int end, int l, int r) {
        if (r < start || end < l) return neutral;
        if (l <= start && end <= r) return tree[node];
        int mid = (start + end) / 2;
        return merge(query(2 * node, start, mid, l, r), 
                     query(2 * node + 1, mid + 1, end, l, r));
    }
    
    void build(const vector<T>& arr) { build(1, 0, n - 1, arr); }
    void update(int idx, T val) { update(1, 0, n - 1, idx, val); }
    T query(int l, int r) { return query(1, 0, n - 1, l, r); }
};
 
// ======================= MAIN TEMPLATE =======================
 
void solve() {
    ll n;
    cin>>n;
    vll v(n);
    cin>>v;
    vll pre(n+1);
    rep(i,1,n)pre[i] = pre[i-1] + v[i-1];
    ll ans = 0;
    map<ll,ll>mp;
    if(n >= 2) mp[pre[1]]++;
    for (int j = 2; j < n; j++)
    {
        if(pre[n] - pre[j] + 1 != 0 && pre[j] % (pre[n] - pre[j] + 1) == 0){
            ll x = pre[j]/(pre[n] - pre[j] + 1);
            ans += mp[x];
        }else if(pre[n] - pre[j] + 1 == 0 && pre[j] == 0){
            ans += j - 1;
        }
        mp[pre[j]]++;
    }
    cout<<ans;nxt
} 
 
int main() {
    fast_io;
    // sieve(1000000); 
    
    int t = 1; 
    cin >> t;
    while (t--) {
        solve();
    }
    return 0;
}