module

public import C185General.Words

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace C185General
def slackA : Word 3 := ![false,false,true]
def slackB : Word 3 := ![false,true,true]
def mate : Word 3 := ![true,true,false]
def exceptional {m} (w : Word m) := List.ofFn w=List.ofFn slackA ∨ List.ofFn w=List.ofFn slackB
instance {m} (w : Word m) : Decidable (exceptional w) := by unfold exceptional;infer_instance
theorem subcritical_tight_or_exception {m} (w : Word m) (he : e w<4) : allTight w ∨ exceptional w := by
  have h := length_bound w
  have hm : m≤6 := by omega
  interval_cases m <;> revert w <;> decide
theorem exception_three {m} {w : Word m} (h : exceptional w) : ∃ h' : m=3, h' ▸ w=slackA ∨ h' ▸ w=slackB := by
  have hn : m=3 := by rcases h with h|h <;> simpa using congrArg List.length h
  subst m
  exact ⟨rfl,h.imp (fun z => List.ofFn_inj.mp z) (fun z => List.ofFn_inj.mp z)⟩
theorem known_costs : e slackA=3 ∧ e slackB=3 ∧ e mate=4 ∧ allTight mate := by decide
def countAt (m j : ℕ) := (Finset.univ.filter (fun w : Word m => e w=j)).card
def inventory (j : ℕ) := (List.range 8).foldl (fun total i => total+countAt (i+1) j) 0
theorem word_counts : [inventory 1,inventory 2,inventory 3,inventory 4]=[3,4,8,17] := by decide
theorem positive_cost {m} (w : Word m) (hm : 0<m) : 0<e w := by have := length_bound w;omega
end C185General
