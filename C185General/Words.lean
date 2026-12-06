module

public import C185Interface.Ternary

public import C185Grade.Path

@[expose] public section
noncomputable section
open C185Grade
namespace C185General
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
def allTight {m} (w : Word m) := ∀ k : Fin m, if w k then d w k.castSucc=d w k.succ+1 else d w k.succ=d w k.castSucc+1
instance {m} (w : Word m) : Decidable (allTight w) := by unfold allTight;infer_instance
theorem links {m} (w : Word m) (k : Fin m) :
    L w (k.val+1)=(if w k then 0 else L w k.val+1) ∧
    R w k.val=(if w k then R w (k.val+1)+1 else 0) := by
  have h := k.isLt
  constructor
  · cases h' : w k <;> simp [L,run,valAt,h,h']
  · change run _ (m-k.val)=_
    rw [show m-k.val=m-(k.val+1)+1 by omega,run]
    simp [valAt,R,show m-1-(m-(k.val+1))=k.val by omega,h]
theorem profile {m} (w : Word m) : Profile (rel w) (d w) := by
  constructor
  · rintro i j ⟨k,h|h⟩ <;> obtain ⟨g,rfl,rfl⟩ := h <;> obtain ⟨p,q⟩ := links w k <;>
      cases z : w k <;> simp [letters,z] at g p q <;>
      simp only [d,Fin.val_succ,Fin.val_castSucc] <;> omega
  · intro i hi
    change 0<max (L w i.val) (R w i.val) at hi
    by_cases h : R w i.val≤L w i.val
    · have pos : i.val≠0 := by intro hn; rw [hn] at h hi;simp [L,run] at h hi;omega
      let k : Fin m := ⟨i.val-1,by have := i.isLt;omega⟩
      have eq : k.succ=i := Fin.ext (by dsimp [k];omega)
      rw [←eq] at h hi ⊢
      obtain ⟨p,q⟩ := links w k
      simp only [Fin.val_succ] at h hi
      cases z : w k <;> simp [z] at p q
      · refine ⟨k.castSucc,⟨k,.inr ⟨by simp [letters,z],rfl,rfl⟩⟩,?_⟩
        simp only [d,Fin.val_succ,Fin.val_castSucc];omega
      · omega
    · have pos : i.val<m := by
        by_contra! hn;have z : m-i.val=0 := by omega
        have : R w i.val=0 := by simp [R,z,run]
        omega
      let k : Fin m := ⟨i.val,pos⟩
      have eq : k.castSucc=i := Fin.ext rfl
      rw [←eq] at h hi ⊢
      obtain ⟨p,q⟩ := links w k
      simp only [Fin.val_castSucc] at h hi
      cases z : w k <;> simp [z] at p q
      · omega
      · refine ⟨k.succ,⟨k,.inl ⟨by simp [letters,z],rfl,rfl⟩⟩,?_⟩
        simp only [d,Fin.val_succ,Fin.val_castSucc];omega

theorem profile_unique {I : Type*} {A : I→I→Prop} {p q : I→ℕ} (P : Profile A p) (Q : Profile A q) : p=q := by
  suffices le : ∀ (u v : I→ℕ), Profile A u → Profile A v → ∀ i, u i≤v i from
    funext fun i => le_antisymm (le p q P Q i) (le q p Q P i)
  intro u v U V i
  generalize hn : u i=n
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    obtain ⟨j,g,hh⟩ := U.witness i (by omega)
    have := ih j (by omega)
    have := V.step _ _ g
    omega
theorem length_bound {m} (w : Word m) : m≤2*e w :=
  connected_length (a:=letters w) (fun i => by cases z : w i <;> simp [letters,z]) (profile w)

theorem represents {m} (a : Cell m) (h : ∀ i,a i≠0) : ∃ w : Word m,letters w=a := by
  refine ⟨fun i => decide (a i=1),funext fun i => ?_⟩
  have b := h i;have := (a i).isLt
  rcases show a i=1 ∨ a i=2 by omega with v|v <;> simp [letters,v]
end C185General
