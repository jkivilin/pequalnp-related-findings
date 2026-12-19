# Independent unfolding of SP365.tseitin_Gb_lower (Final.lean sha256 e9976957...86ad2)
Written from the Lean file only, before reading the paper.

Closure (meta-walk of type, non-theorem values; all user constants at lines <= 11090):
SP364.{Gb,gbAdj,instDecidableRelProdFinAdjGb,lexOrient}; SP361.Orient; SP362.{Orient,TVar,ELab,Clause,
tseitin,edgePos,edgePair,vertexCl,incE,Bv,cob,cobVal}; SP362B.toO; SP363.{Fm,Fm.size,Fm.depth,Fm.bot,
Fm.and2,Fm.iff,Fm.recAx,Fm.Eqv,litFm,clauseFm,Step,Valid,Refutation,Refutation.size,Refutation.depth}.
Rest is Mathlib (Nat.floor/ceil on R, Real.log, rpow, ZMod, SimpleGraph, Finset.sum, Sym2).

## Graph G_b
Vertices (i,k) in [b]x[b] (0-indexed), n = b^2.
Edges: path edges {(i,k),(i,k+1)} for k+1<b; cross edges {(i,j),(j,i)} for i != j.
(i,i) has no cross edge. |E| = b(b-1) + b(b-1)/2 = 3b(b-1)/2, max degree 3.
Orientation lexOrient: x -> y iff x <_lex y. Path edges (i,k)->(i,k+1); cross (i,j)->(j,i) when i<j.
toO: repackaging of the same relation (identical fields).

## Tseitin formula F = tseitin(G_b, q, lexOrient, chg)
Variables: x_{e,a}, e in E(G_b), a in Z/q  (one-hot encoding of y_e in Z/q).
B_{v,e} = (1_v(tail) - 1_v(head)) = +1 if v = tail(e), -1 if v = head(e), 0 else.
Clauses (literal (x,true)=x, (x,false)=~x; clause = Finset of literals):
 1. for each e: OR_{a in Z/q} x_{e,a}
 2. for each e, a != a': ~x_{e,a} v ~x_{e,a'}
 3. for each v and each y in (Z/q)^E with sum_{e ∋ v} B_{v,e} y_e != chg(v):
    OR_{e ∋ v} ~x_{e,y_e}   (only y restricted to edges at v matters).
So F says: y_e is a well-defined Z/q value per edge and for each v,
 sum_{out-edges} y_e - sum_{in-edges} y_e = chg(v) (mod q).
chg: arbitrary function [b]x[b] -> Z/q. No hypothesis sum chg != 0 in the lower bound (if sum=0 F is
satisfiable, soundness gives no refutation; statement vacuous for those chg, harmless).
tseitin_Gb_unsat: sum chg != 0 -> no Boolean assignment satisfies all clauses.

## Proof system (SP363)
Atoms: Var ⊕ Fr, Var = E(G_b) x Z/q, Fr an arbitrary Type of fresh atoms (no axioms on them).
Formulas Fm p: var a | neg X | disj [X1..Xk] (k>=0) | mod j [X1..Xk], j in Z/p.
  eval: disj = any true; mod j l = (#true children mod p == j).
size: var 1; neg 1+size; disj/mod 1+sum of children (tree size, j not counted).
depth: var 0; neg X = depth X (negation free); disj/mod 1+max children (0 if none).
bot = disj []. and2 A B = neg(disj[neg A, neg B]); iff P Q = and2(disj[neg P,Q], disj[P,neg Q]).
recAx j l B = iff (mod j (l++[B])) (disj [and2 (mod j l) (neg B), and2 (mod (j-1) l) B]).
Eqv: least congruence (refl/symm/trans, under neg) with
  disj l ≡ disj l' when every child of each side is ≡ to some child of the other (set reading),
  mod j l ≡ mod j l' when a bijection of positions matches ≡ children (multiset reading),
  disj [X] ≡ X.
Step F prev Y (Y is accepted when Y ≡ the scheme instance):
  init: Y ≡ disj(literals of C), C ∈ F, literal x -> var x, ~x -> neg(var x)
  em: A v ~A
  weak1: X∈prev ⊢ disj[X,B]
  weak2: X∈prev, X ≡ disj Γ ⊢ disj(Γ++Δ)
  cut: X1≡disj(Γ++[A]), X2≡disj(Δ++[neg A]) ⊢ disj(Γ++Δ)
  merge: X ≡ disj(disj Γ :: Δ) ⊢ disj(Γ++Δ); unmerge: converse
  mod0: MOD_{p,0}();  modj: ~MOD_{p,j}() for j≠0
  recur: recAx j l B  (axiom 2.1)
  cl1..cl4: B v X v ~Y;  B v ~X v Y;  ~B v ~Y v Z;  ~B v Y v ~Z
     with X=MOD_j(l), Y=MOD_j(l,B), Z=MOD_{j-1}(l).
Valid: list where each line follows by Step from all earlier lines (reuse allowed: dag-like).
Refutation: Valid list whose last element is ≡ bot.
R.size = sum of tree sizes of lines; R.depth = max line depth.
Soundness proven in-file (no_refutation_of_sat).

## Statement
∀ q ∈ {2,3} (2≤q≤3), ∀ b ≥ 10^160, ∀ prime p with p ∤ q, ∀ chg:[b]^2→Z/q, ∀ type Fr,
∀ refutation R of F in the system above with fresh atoms Fr, ∀ d ≥ 1 with depth(R) ≤ d:
  ⌊ b^{7/80} / (2·10^11) ⌋  <  100 (p+1) ((p−1) ⌈4 ln(4 S + 4)⌉)^d,   S = size(R).
(floor/ceil are Nat.floor/Nat.ceil over R, b^{7/80} real rpow, ln natural log.)
Size form: 4S+4 > exp( ((L/(100(p+1)))^{1/d}/(p−1) − 1)/4 ), L = the floor above.
At b = 10^160, L = 500 and the inequality is trivial (RHS ≥ 300·9). Content is asymptotic:
S ≥ exp(Ω(b^{7/(80d)})/((p-1)·(100(p+1))^{1/d}))/4 ≈ exp(n^{7/(160 d)}) form with n=b^2.

## After reading Xiao Sec. 2 / Thm 1.1 (written after the unfolding above)
- Graph, orientation, B sign convention, variables x_{e,a}, both clause kinds: match (0- vs 1-indexed).
- Charge: paper fixes total sum 1 (unit at (1,1)); Lean: every chg (zero-sum vacuous by soundness).
- Bound: paper (C_p log(S+2))^d >= b^{1/100}, b large; proof form floor(b^{1/100}) < 100(p+1)((p-1)ceil(4log(4S+4)))^d.
  Lean replaces floor(b^{1/100}) by floor(b^{7/80}/(2e11)) which is >= b^{1/100} for b >= 10^146;
  hence Lean => (1.1) with C_p = 1000(p^2-1), b >= 10^160.
- Proof system: all rules present; set/multiset/singleton identifications via Eqv congruence; no
  reassociation (paper says the same); merging only on whole lines (same); depth/size same conventions.
- Not in Lean statement: width <= 3, N = 3qb(b-1)/2, O(N) clauses.
- Lean checks: nonempty_b1 (degenerate b=1 instance has a 1-line refutation) compiles;
  Gb 3 has 9 edges, cross adjacency and lex orientation as expected.
