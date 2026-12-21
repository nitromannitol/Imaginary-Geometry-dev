import IGBlueprint.Lib.N28_2ConfinedTrialClock
import IGBlueprint.Lib.N28_2LateBankFilter

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Two representatives identical on the same initial live interval
have exactly the same frozen normalized secant choice. The predicate
selecting the lift is literally equal: both ordered secants and
the infinite-past normalization inspect only that live interval. -/
theorem logSecants_congr_initial {I : Set ℝ} {f g : ℝ→ℂ}
    (hI : I.Nonempty) (hDown : ∀ t∈I,Iic t⊆I) (hEq : EqOn f g I) :
    logSecants I f=logSecants I g := by
  obtain ⟨t₀,ht₀⟩ := hI
  have hEarly : ∀ᶠ u in atBot,u∈I :=
    (eventually_le_atBot t₀).mono fun u hu=>hDown t₀ ht₀ hu
  have hLift (a : ℝ→ℝ→ℝ) : liftedSecants I f a ↔ liftedSecants I g a := by
    unfold liftedSecants
    constructor
    · rintro ⟨hc,ha⟩
      refine ⟨hc,fun p hp=>?_⟩
      simpa only [hEq hp.1,hEq hp.2.1] using ha p hp
    · rintro ⟨hc,ha⟩
      refine ⟨hc,fun p hp=>?_⟩
      rw [hEq hp.1,hEq hp.2.1]
      exact ha p hp
  have hNorm (a : ℝ→ℝ→ℝ) :
      (∀ t∈I,∀ᶠ s in atBot,a s t=(f t-f s).arg) ↔
        (∀ t∈I,∀ᶠ s in atBot,a s t=(g t-g s).arg) := by
    constructor <;> intro h t ht
    · filter_upwards [h t ht,hEarly] with s hs hsi
      rwa [hEq ht,hEq hsi] at hs
    · filter_upwards [h t ht,hEarly] with s hs hsi
      rwa [hEq ht,hEq hsi]
  unfold logSecants
  congr 1
  funext a
  exact propext (and_congr (hLift a) (hNorm a))

/-- The confined cap read preserves the entire actual reference
passage on live clocks, including its normalized real secants and
therefore the terminal wall index. -/
theorem confined_passage_terminalIndex {V W : Window} {z : ℂ} {a b : Ray}
    {p : Seed} {θ : ℝ} (j : ℤ)
    (hLive : ∀ t,Ray.live (around V z) a t ↔ Ray.live (around W z) b t)
    (hRead : ∀ t,Ray.live (around V z) a t →
      Ray.atClock (around V z) a t=Ray.atClock (around W z) b t) {x : ℝ} {m : ℤ} :
    (Passage.fromRay V z a p θ j).terminalIndex x m →
      (Passage.fromRay W z b p θ j).terminalIndex x m := by
  let A := Passage.fromRay V z a p θ j
  let B := Passage.fromRay W z b p θ j
  let I := {t|Ray.live (around V z) a t}
  let J := {t|Ray.live (around W z) b t}
  have hIJ : I=J := by ext t;exact hLive t
  have hI : I.Nonempty := ⟨Ray.endTime (around V z) a 0,⟨0,le_rfl⟩⟩
  have hDown (t : ℝ) (ht : t∈I) : Iic t⊆I := by
    obtain ⟨n,hn⟩ := ht
    exact fun u hu=>⟨n,hu.trans hn⟩
  let f := deck j∘Ray.logPath (around V z) a
  let g := deck j∘Ray.logPath (around W z) b
  have hEq : EqOn f g I := by
    intro t ht
    simp only [f,g,Function.comp_apply,Ray.logPath,hRead t ht]
  have hSec : logSecants I f=logSecants J g := by
    rw [←hIJ]
    exact logSecants_congr_initial hI hDown hEq
  have hPos (u : ℝ) (hu : u∈I) : A.pos u=B.pos u := by
    change Complex.exp (f u)+z=Complex.exp (g u)+z
    rw [hEq hu]
  have hArg (u v : ℝ) (hu : u∈I) (hv : v∈I) : A.arg u v=B.arg u v := by
    change logSecants I f u v+expTurn (f u) (f v)=logSecants J g u v+expTurn (g u) (g v)
    rw [hSec,hEq hu,hEq hv]
  have hLate : late A.I=late B.I := congrArg late hIJ
  have hInside : ∀ᶠ u in late A.I,u∈I := by
    obtain ⟨s,hs⟩ := hI
    exact (eventually_late_iff hI).2 ⟨s,hs,fun u hu _=>hu⟩
  intro h
  change B.terminalIndex x m
  change A.terminalIndex x m at h
  unfold Passage.terminalIndex at h ⊢
  rw [←hLate]
  refine ⟨h.1.congr' (hInside.mono fun u hu=>hPos u hu),?_⟩
  filter_upwards [h.2,hInside] with u hu hui
  refine ⟨hPos u hui ▸ hu.1,?_⟩
  rw [←hPos u hui]
  apply hu.2.congr'
  filter_upwards [hInside] with v hv
  exact hArg u v hui hv

end IGBlueprint.Lib.N28_2
