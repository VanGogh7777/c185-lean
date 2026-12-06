module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Poisson.Basic

/-! Standalone exact B146 statement surface for Theorem 1 of the frozen
C185 manuscript. No candidate-local imports or claimed auxiliary results. -/
@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Finset Polynomial
open scoped NNReal ENNReal Topology

namespace C185Ternary

theorem blankBound : 0 < (3 : ℕ) := Nat.zero_lt_succ 2
theorem firstBound : 1 < (3 : ℕ) := Nat.one_lt_succ_succ 1
theorem secondBound : 2 < (3 : ℕ) := Nat.lt_succ_self 2

abbrev blank : Fin 3 := (0 : Fin 3)
abbrev first : Fin 3 := (1 : Fin 3)
abbrev second : Fin 3 := (2 : Fin 3)

@[simp] theorem blank_eq : blank = 0 := rfl
theorem blank_constructor : blank = ⟨0, blankBound⟩ := rfl
@[simp] theorem first_eq : first = 1 := rfl
theorem first_constructor : first = ⟨1, firstBound⟩ := rfl
@[simp] theorem second_eq : second = 2 := rfl
theorem second_constructor : second = ⟨2, secondBound⟩ := rfl

theorem padBound {n : ℕ} (d L : ℕ) (j : Fin n) (inside : d ≤ j.val ∧ j.val < d + L) : j.val - d < L :=
  Nat.sub_lt_left_of_lt_add inside.1 inside.2

theorem leftBound {m : ℕ} (e : Fin m) (k : Fin e.val) : k.val < m :=
  Nat.lt_trans k.isLt e.isLt

theorem rightBound {m : ℕ} (e : Fin m) (k : Fin (m - e.val - 1)) : e.val + 1 + k.val < m :=
  Nat.lt_of_lt_of_eq
    (Nat.add_lt_add_left
      (Nat.lt_of_lt_of_eq k.isLt (Nat.sub_sub m e.val 1)) (e.val + 1))
    (Nat.add_sub_of_le (Nat.succ_le_of_lt e.isLt))

theorem readXBound (N m : ℕ) (a : Fin (N + 1 - m) × Fin (N + 1 - m)) (j : Fin m) :
    a.1.val + j.val < N :=
  Nat.lt_of_lt_of_le
    (Nat.add_lt_add_left j.isLt a.1.val)
    (Nat.le_of_lt_succ (Nat.add_lt_of_lt_sub (b := m) a.1.isLt))

theorem readYBound (N m : ℕ) (a : Fin (N + 1 - m) × Fin (N + 1 - m)) (j : Fin m) :
    a.2.val + (m - (j.val + 1)) < N :=
  Nat.lt_of_lt_of_le
    (Nat.add_lt_add_left
      (Nat.sub_lt_of_pos_le (Nat.zero_lt_succ j.val) (Nat.succ_le_of_lt j.isLt)) a.2.val)
    (Nat.le_of_lt_succ (Nat.add_lt_of_lt_sub (b := m) a.2.isLt))

end C185Ternary


namespace C185Physical


structure LinearTail (μ : Measure ℝ) (c r : ℝ) : Prop where
  supported : ∀ᵐ x ∂μ, x ∈ Ioc (0 : ℝ) 1
  slope : 0 < c
  radius : 0 < r
  cdf : ∀ {x : ℝ}, 0 ≤ x → x ≤ r → μ (Iic x) = ENNReal.ofReal (c*x)

end C185Physical

namespace C185Fine


abbrev Cell (m : ℕ) := Fin m → Fin 3

variable {I Y Z : Type*} [Fintype Y] [Fintype Z]
def Rows (K : I → Y → ℝ) : Prop := ∀ i, (∀ y, 0 ≤ K i y) ∧ ∑ y, K i y = 1
def runK (u : I → ℝ) (K : I → Y → ℝ) (y : Y) := ∑' i, u i * K i y

end C185Fine

namespace C185Square


abbrev Site (N : ℕ) := Fin (N+1) × Fin (N+1)

abbrev Edge (N : ℕ) := Fin N × Fin N
def code (s a b : ℝ) : Fin 3 := if a < s*b then C185Ternary.first else if b < s*a then C185Ternary.second else C185Ternary.blank
def squareField (N : ℕ) (s : ℝ) (x : Site N → ℝ) (e : Edge N) : Fin 3 :=
  code s (x (e.1.castSucc,e.2.succ)) (x (e.1.succ,e.2.castSucc))

abbrev grid (N : ℕ) (μ : Measure ℝ) := Measure.pi fun _ : Site N => μ

def fullMass (N : ℕ) (μ : Measure ℝ) (s : ℝ) (w : Edge N → Fin 3) :=
  (grid N μ).real (squareField N s ⁻¹' {w})

end C185Square

namespace C185Multi
open C185Square


abbrev Field (N : ℕ) := Edge N → Fin 3

end C185Multi

namespace C185Collar
open C185Square


def law {Ω T : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → T) (t : T) :=
  μ.real (f ⁻¹' {t})

abbrev Start (N m : ℕ) := Fin (N+1-m) × Fin (N+1-m)
def edge (N m : ℕ) (a : Start N m) (j : Fin m) : Edge N :=
  (⟨a.1.val+j.val, C185Ternary.readXBound N m a j⟩,
   ⟨a.2.val+(m-(j.val+1)), C185Ternary.readYBound N m a j⟩)
def read (N m : ℕ) (w : Edge N → Fin 3) (a : Start N m) : C185Fine.Cell m :=
  fun j => w (edge N m a j)

end C185Collar

namespace C185Scan
open C185Square C185Collar


abbrev Cell := C185Fine.Cell
def padAt {n L : ℕ} (d : ℕ) (u : Cell L) : Cell n :=
  fun j =>
    if hc : d ≤ j.val ∧ j.val < d+L then
      u ⟨j.val-d, C185Ternary.padBound d L j hc⟩
    else
      C185Ternary.blank
def pad {L : ℕ} (a b : ℕ) (u : Cell L) : Cell (a+L+b) := padAt a u

abbrev winLen (L : ℕ) : ℕ := 8+L+8
def scanHit {N L : ℕ} (u : Cell L) (w : Edge N → Fin 3)
    (a : Start N (winLen L)) : Prop :=
  C185Collar.read N (winLen L) w a = pad 8 8 u
def countScan {N L : ℕ} (u : Cell L) (w : Edge N → Fin 3) : ℕ := by
  classical exact ∑ a : Start N (winLen L), if scanHit u w a then 1 else 0

end C185Scan

namespace C185Native
open C185Scan


def radiusWord {L : ℕ} (u : Cell L) (k : ℕ) : Cell (k+L+k) := pad k k u

end C185Native

namespace C185Grade


def unitLaw : Measure ℝ := volume.restrict (Ioc 0 1)
def base (μ : Measure ℝ) (k : ℕ) := if k=0 then μ else unitLaw
def weight (c : ℝ) (k : ℕ) := if k=0 then 1 else c
variable {I : Type*} [Fintype I]
def amplitude (d : I → ℕ) (c : ℝ) := ∏ i, weight c (d i)

def orderCone (R : I → I → Prop) (d : I → ℕ) : Set (I → ℝ) :=
  {x | ∀ i j, R i j → d i=d j+1 → x i < x j}
def coeff (R : I → I → Prop) (d : I → ℕ) (μ : Measure ℝ) (c : ℝ) :=
  amplitude d c * (Measure.pi fun i => base μ (d i)).real (orderCone R d)

abbrev Cell (m : ℕ) := C185Fine.Cell m
def sign (y a : Fin 3) : ℝ := if y = C185Ternary.blank then (if a = C185Ternary.blank then 1 else -1) else if a = y then 1 else 0
def signed {m} (y a : Cell m) := ∏ i, sign (y i) (a i)
def arrows {m : ℕ} (a : Cell m) (i j : Fin (m+1)) :=
  ∃ e : Fin m, (a e = C185Ternary.first ∧ i=e.castSucc ∧ j=e.succ) ∨ (a e = C185Ternary.second ∧ i=e.succ ∧ j=e.castSucc)

def leftPart {m} (a : Cell m) (e : Fin m) : Cell e.val := fun k => a ⟨k.val, C185Ternary.leftBound e k⟩
def rightPart {m} (a : Cell m) (e : Fin m) : Cell (m-e.val-1) := fun k => a ⟨e.val+1+k.val, C185Ternary.rightBound e k⟩

end C185Grade

namespace C185General
open C185Grade C185Physical
open scoped Polynomial


abbrev Word (m : ℕ) := Fin m → Bool
def letters {m} (w : Word m) : Cell m := fun i =>
  if w i then C185Ternary.first else C185Ternary.second
def run (w : ℕ → Bool) : ℕ → ℕ
 | 0 => 0
 | n+1 => if w n then run w n+1 else 0
def valAt {m} (w : Word m) (k : ℕ) := if h : k<m then w ⟨k,h⟩ else false
def L {m} (w : Word m) (k : ℕ) := run (fun i => !(valAt w i)) k
def R {m} (w : Word m) (k : ℕ) := run (fun i => valAt w (m-1-i)) (m-k)
def d {m} (w : Word m) (i : Fin (m+1)) := max (L w i.val) (R w i.val)
def e {m} (w : Word m) := ∑ i, d w i
def rel {m} (w : Word m) := arrows (letters w)
def alpha {m} (w : Word m) := coeff (rel w) (d w)

def slackA : Word 3 := ![false,false,true]
def slackB : Word 3 := ![false,true,true]
def mate : Word 3 := ![true,true,false]
def exceptional {m} (w : Word m) := List.ofFn w=List.ofFn slackA ∨ List.ofFn w=List.ofFn slackB
instance {m} (w : Word m) : Decidable (exceptional w) := by unfold exceptional;infer_instance

def runPoly {m} (w : Word m) (μ : Measure ℝ) (c : ℝ) : ℝ[X] :=
  if m=0 then 1 else if e w≤4 then C (alpha w μ c)*X^(e w) -
    (if exceptional w then C (alpha mate μ c/3)*X^4 else 0) else 0

def decode {m} (a : Cell m) : Word m := fun i => decide (a i = C185Ternary.first)
def testPoly (μ : Measure ℝ) (c : ℝ) {m} (a : Cell m) : ℝ[X] :=
  if h : ∃ k, a k = C185Ternary.blank then
    testPoly μ c (leftPart a h.choose)*testPoly μ c (rightPart a h.choose)
  else runPoly (decode a) μ c
termination_by m
decreasing_by all_goals have := h.choose.isLt;omega
def cellPoly (μ : Measure ℝ) (c : ℝ) {m} (y : Cell m) : ℝ[X] :=
  ∑ a : Cell m, C (signed y a)*testPoly μ c a

def MatchTo (k : ℕ) (μ ν : Measure ℝ) (c b : ℝ) :=
  ∀ (m : ℕ), 0<m → ∀ w : Word m, e w≤k → alpha w μ c=alpha w ν b

structure Material where
  μ : Measure ℝ
  prob : IsProbabilityMeasure μ
  atomless : NullSingletonClass μ
  slope : ℝ
  radius : ℝ
  tail : LinearTail μ slope radius
attribute [instance] Material.prob Material.atomless
abbrev Pair := Bool→Material
def submatch (P : Pair) := MatchTo 3 (P true).μ (P false).μ (P true).slope (P false).slope
def coeffAt (P : Pair) (v : Bool) {m} (y : C185Fine.Cell m) (j : ℕ) := (cellPoly (P v).μ (P v).slope y).coeff j
def lowBlank (P : Pair) {m} (y : C185Fine.Cell m) := ∀ j<4,coeffAt P true y j=0
def ordinary (P : Pair) {m} (y : C185Fine.Cell m) := ¬(lowBlank P y ∧ coeffAt P true y 4≠coeffAt P false y 4)
noncomputable instance (P : Pair) {m} (y : C185Fine.Cell m) : Decidable (ordinary P y) :=
  Classical.propDecidable _

end C185General

namespace C185Interior
open C185General C185Scan C185Native
open scoped Classical


abbrev ShortWord := Σ l : Fin 9, Cell l.val
def Ends (u : ShortWord) : Prop :=
  ∃ i j : Fin u.1.val, i.val=0 ∧ j.val+1=u.1.val ∧ u.2 i ≠ C185Ternary.blank ∧ u.2 j ≠ C185Ternary.blank
def Labels (P : Pair) :=
  {u : ShortWord // Ends u ∧ ¬ordinary P (radiusWord u.2 8)}
def labelsElements (P : Pair) : Finset (Labels P) :=
  (@Subtype.fintype ShortWord
    (fun u => Ends u ∧ ¬ordinary P (radiusWord u.2 8))
    (fun _ => inferInstance) inferInstance).elems

theorem labelsElements_complete (P : Pair) (u : Labels P) : u ∈ labelsElements P :=
  (@Subtype.fintype ShortWord
    (fun v => Ends v ∧ ¬ordinary P (radiusWord v.2 8))
    (fun _ => inferInstance) inferInstance).complete u

instance labelsFintype (P : Pair) : Fintype (Labels P) :=
  Fintype.mk (labelsElements P) (labelsElements_complete P)

def beta (P : Pair) (v : Bool) (u : Labels P) : ℝ≥0 :=
  Real.toNNReal (coeffAt P v (radiusWord u.val.2 8) 4)
def shapeRate (P : Pair) (B : ℝ≥0) (v : Bool) (u : Labels P) : ℝ≥0 :=
  B^2*beta P v u

end C185Interior

namespace C185Poisson


def tv {X : Type*} (u v : X → ℝ) := (∑' x, |u x - v x|) / 2

variable {ι : Type*} [Fintype ι]
def pois (r : ι → ℝ≥0) (k : ι → ℕ) := (Measure.pi (fun i => poissonMeasure (r i))).real {k}

end C185Poisson

namespace C185CutScan
open C185Square C185Multi C185General C185Interior C185Scan C185Collar


def collared (P : Pair) {N : ℕ} (w : Field N) : Labels P→ℕ :=
  fun u=>countScan u.val.2 w

def fiberPush {X Y : Type*} (g : X→Y) (u : X→ℝ) (y : Y) : ℝ :=
  ∑' x : g ⁻¹' {y}, u x.val
def scanLaw (P : Pair) (N : ℕ) (v : Bool) (s : ℝ) : (Labels P→ℕ)→ℝ :=
  law (grid N (P v).μ) (collared P ∘ squareField N s)

end C185CutScan
open C185Square C185Multi C185General C185Fine C185Interior C185Poisson C185CutScan Filter
open scoped NNReal Topology

namespace C185HeadlineReview

theorem fixed_pair_whole_square (P : Pair) (M : submatch P)
    {s : ℕ → ℝ} {B : ℝ≥0}
    (hs : ∀ N, 0 < s N) (h0 : Tendsto s atTop (𝓝 0))
    (hB : Tendsto (fun N : ℕ => (N : ℝ) * (s N)^2) atTop (𝓝 (B : ℝ))) :
    (∀ N (v : Bool),
      fiberPush (collared P) (fullMass N (P v).μ (s N)) = scanLaw P N v (s N)) ∧
    (∀ v : Bool, Tendsto (fun N =>
      tv (scanLaw P N v (s N)) (pois (shapeRate P B v))) atTop (𝓝 0)) ∧
    (∃ R : (N : ℕ) → (Labels P → ℕ) → C185Multi.Field N → ℝ,
      (∀ N, Rows (R N)) ∧
      Tendsto (fun N => max
        (tv (fullMass N (P false).μ (s N)) (runK (pois (shapeRate P B false)) (R N)))
        (tv (fullMass N (P true).μ (s N)) (runK (pois (shapeRate P B true)) (R N))))
        atTop (𝓝 0) ∧
      Tendsto (fun N => max
        (tv (fullMass N (P false).μ (s N)) (runK (scanLaw P N false (s N)) (R N)))
        (tv (fullMass N (P true).μ (s N)) (runK (scanLaw P N true (s N)) (R N))))
        atTop (𝓝 0)) ∧
    Tendsto (fun N => tv (fullMass N (P false).μ (s N)) (fullMass N (P true).μ (s N)))
      atTop (𝓝 (tv (pois (shapeRate P B false)) (pois (shapeRate P B true)))) := by
  sorry

end C185HeadlineReview
