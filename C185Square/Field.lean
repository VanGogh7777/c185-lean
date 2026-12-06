module

public import C185Interface.Ternary

public import C185Square.Sampling
public import C185Fine.Experiment

@[expose] public section

noncomputable section
open MeasureTheory Set
namespace C185Square

/-- 0 denotes inactive, 1 denotes > (left low), 2 denotes < (right low).
The first-branch convention on an impossible double trigger is immaterial for
positive physical heights and widths at most one. -/
def code (s a b : ℝ) : Fin 3 := if a < s*b then C185Ternary.first else if b < s*a then C185Ternary.second else C185Ternary.blank

def cell (m : ℕ) (s : ℝ) (x : Fin (m+1) → ℝ) : C185Fine.Cell m :=
  fun j => code s (x j.castSucc) (x j.succ)

theorem measurable_cell (m : ℕ) (s : ℝ) : Measurable (cell m s) := by
  apply Measurable.of_eval
  intro j
  exact Measurable.ite (measurableSet_lt (measurable_pi_apply _) (measurable_const.mul (measurable_pi_apply _)))
    measurable_const (Measurable.ite (measurableSet_lt (measurable_pi_apply _) (measurable_const.mul (measurable_pi_apply _))) measurable_const measurable_const)

abbrev Edge (N : ℕ) := Fin N × Fin N
def squareField (N : ℕ) (s : ℝ) (x : Site N → ℝ) (e : Edge N) : Fin 3 :=
  code s (x (e.1.castSucc,e.2.succ)) (x (e.1.succ,e.2.castSucc))

def edgeAt (N m : ℕ) (b : Fin (blocks N m)) (j : Fin m) : Edge N :=
  let lo := vertex N m (anchor N m b) j.castSucc
  let hi := vertex N m (anchor N m b) j.succ
  let ha := vertex_adjacent N m (anchor N m b) j
  (⟨lo.1.val, by have h := hi.1.isLt; dsimp [hi,lo] at *; omega⟩,
   ⟨hi.2.val, by have h := lo.2.isLt; dsimp [hi,lo] at *; omega⟩)

def readField (N m : ℕ) (w : Edge N → Fin 3) (b : Fin (blocks N m)) : C185Fine.Cell m :=
  fun j => w (edgeAt N m b j)

/-- This readout needs the observed letters alone, never the underlying heights. -/
theorem readField_eq (N m : ℕ) (s : ℝ) (x : Site N → ℝ) :
    readField N m (squareField N s x) = fun b => cell m s (extract N m x b) := by
  funext b j
  have h := vertex_adjacent N m (anchor N m b) j
  unfold readField squareField cell extract siteAt
  congr 2
  · apply Prod.ext
    · rfl
    · exact Fin.ext h.2

def cellMass (m : ℕ) (μ : Measure ℝ) (s : ℝ) (y : C185Fine.Cell m) :=
  (oneBlock m μ).real ((cell m s) ⁻¹' {y})

def fieldMass (N m : ℕ) (μ : Measure ℝ) (s : ℝ) (w : Fin (blocks N m) → C185Fine.Cell m) :=
  (grid N μ).real {x | readField N m (squareField N s x) = w}

theorem cell_normalized (m : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    ∑ y, cellMass m μ s y = 1 := by
  simpa [cellMass] using sum_measureReal_preimage_singleton (μ := oneBlock m μ)
    Finset.univ (f := cell m s) (fun y _ => measurable_cell m s (measurableSet_singleton y))

/-- Every ordered ternary allocation, including every required zero, has
the exact B4 independent-block mass on the single physical square. -/
theorem fieldMass_eq (N m : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    fieldMass N m μ s = C185Fine.word (blocks N m) (cellMass m μ s) := by
  funext w
  let S := univ.pi fun b => (cell m s) ⁻¹' {w b}
  have hm : MeasurableSet S := MeasurableSet.univ_pi fun b => measurable_cell m s (measurableSet_singleton _)
  have he : {x | readField N m (squareField N s x) = w} = extract N m ⁻¹' S := by
    ext x
    simp [readField_eq,S,funext_iff]
  rw [fieldMass,he,(extract_preserves N m μ).measureReal_preimage hm.nullMeasurableSet]
  simp [S,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod,C185Fine.word,cellMass]

end C185Square
