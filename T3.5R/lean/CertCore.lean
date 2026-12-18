import Init

/-! Integer certificates for the unrounded mechanical-coordinate step log.
Each packed number stores the 22 signed endpoints using 224 bits per
endpoint. The first pair is the starting x interval. The final pair is
the full-step acceleration interval. -/
namespace Rotor.Cert

def S : Int := 2^160
def H : Int := 2^154
def E8 : Int := 100000000

structure I where
  lo : Int
  hi : Int
deriving Repr, BEq

def point (a : Int) : I := ⟨a,a⟩
def zero : I := point 0
def add (x y : I) : I := ⟨x.lo + y.lo,x.hi + y.hi⟩
def sub (x y : I) : I := ⟨x.lo - y.hi,x.hi - y.lo⟩
def div (x : I) (d : Int) : I := ⟨x.lo / d, -((-x.hi) / d)⟩
def box (a d : Int) : I := div (point (a*S)) d
def mul (x y : I) : I :=
  let a := x.lo * y.lo
  let b := x.lo * y.hi
  let c := x.hi * y.lo
  let d := x.hi * y.hi
  div ⟨min (min a b) (min c d), max (max a b) (max c d)⟩ S

inductive Model | outerA | lowerA | smallA | smallB deriving Repr, BEq
def Model.sign : Model → Int | .lowerA => 1 | _ => -1
def Model.c (m : Model) := box (5 + m.sign) 100
def Model.b (m : Model) :=
  box (-3 * ((if m == .smallB then 12000000000000 else 10954931640625) + m.sign * 10000000000)) 1000000000000
def Model.a (m : Model) := box (5 * (-6890625 + m.sign * 10000)) 1000000
def Model.u (m : Model) := box (7*m.sign) 1000

def acc (m : Model) (x v : I) : I :=
  let z := mul x x
  let dr := sub m.c (mul z (sub m.b (mul z (sub m.a (mul z (point (-7*S)))))))
  sub (sub m.u x) (mul (mul (box 15 1000) dr) v)

def atInt (n j : Nat) : Int :=
  Int.ofNat ((n >>> (224 * j)) % (2^224)) - 2^223
def pair (n i : Nat) : I := ⟨atInt n (2*i),atInt n (2*i+1)⟩

structure Record where
  x : I
  v : I
  X : I
  V : I
  rx : I
  rv : I
  x1 : I
  v1 : I
  xt : I
  vt : I
  accn : I
deriving Repr

def read (n : Nat) : Record :=
  ⟨pair n 0,pair n 1,pair n 2,pair n 3,pair n 4,pair n 5,pair n 6,pair n 7,
   pair n 8,pair n 9,pair n 10⟩
def ordered (i : I) : Bool := decide (i.lo ≤ i.hi)
def incl (i j : I) : Bool := decide (j.lo ≤ i.lo) && decide (i.hi ≤ j.hi)
def strict (i j : I) : Bool := decide (j.lo < i.lo) && decide (i.hi < j.hi)
def time : I := ⟨0,H⟩
def guards (m : Model) (r : Record) : Bool :=
  strict r.x r.X && strict r.v r.V &&
  strict (add r.x (mul time r.V)) r.X &&
  strict (add r.v (mul time (acc m r.X r.V))) r.V &&
  acc m r.xt r.vt == r.accn
def boxes (r : Record) : Bool :=
  ordered r.x && ordered r.v && ordered r.X && ordered r.V && ordered r.rx &&
  ordered r.rv && ordered r.x1 && ordered r.v1 && ordered r.xt && ordered r.vt &&
  ordered r.accn && incl r.x r.xt && incl r.v r.vt && incl r.x1 r.xt && incl r.v1 r.vt
end Rotor.Cert
