import IGBlueprint.Lib.N65_4FinT7
import IGBlueprint.Lib.N65_4FinT2
import IGBlueprint.Lib.N65_4FinAsm
import IGBlueprint.Lib.N47_3FinEar

/-!
# Node 65.4: the two banks in fields which agree in a window

`ArmGood'` is `ArmGood` with `RealAt'` at the real points. `twinStep`: two banks with these properties, in fields which agree in the window `U`, are the same up to the exit
from `U`. They have a common start (`arm_start`), and go on together as long as they are in `U` (`go_far`): at interior points by `rides_twin` and `go_ride`, at real
points by `real_go`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N59_1Fin (Meet Ahead Loaded exists_loaded)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N28_2Fin (LocArc)

local notation "I" => unitInterval

/-- What is used about one bank. -/
structure ArmGood' (C : Set Sample) (K : ℝ) (w : Word) (u : ℂ) (b : Steps) (z : ℕ → ℂ) (s : Side) (g : HField) (X : Curve) : Prop where
  start : X.start = pt (-u⁻¹)
  finish : X.finish = pole
  sub : X.trace ⊆ closure half
  stem : X.through (frontier half) = (outwardArrival K w u (s.θ + π) g).stem
  ride : ∀ t ∈ Ioo (0 : ℝ) 1, X.run t ∈ half → Rides K w z s g X t
  real : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ y : ℝ, X.run t = realPt y → RealAt' C K b s g X t y

/-- **Two banks in fields which agree in a window** (`TwinStep` with `ArmGood'`). -/
def TwinStep' : Prop := ∀ K : ℝ, narrow K → ∃ C : Set Sample, Carrier (dual K) C ∧ ∀ (w : Word) (u : ℂ) (b : Steps) (z : ℕ → ℂ) (s : Side)
  (g h : HField) (X Y : Curve), u ∈ H → denseList hWin z → -u⁻¹ ∈ range z → RayGood K w z g → RayGood K w z h →
    ArmGood' C K w u b z s g X → ArmGood' C K w u b z s h Y → ∀ U : Window, -u⁻¹ ∈ points U → outIn K U g = outIn K U h →
      X.through (onSphere U)ᶜ = Y.through (onSphere U)ᶜ

variable {C : Set Sample} {K : ℝ} {w : Word} {u : ℂ} {b : Steps} {z : ℕ → ℂ} {s : Side} {g h : HField} {X Y : Curve}

/-- The part of a curve up to a time of its first piece. -/
theorem through_part (X : Curve) (F : Set Sph) {t : ℝ} (ht : t ∈ I) : (X.through F).part 0 t = X.part 0 (X.firstTime F * t) :=
  N47_3Fin.part_part0 X (N15_4Fin.ft_mem F X) ht

/-- **The common start.** -/
theorem arm_start (hk : flowing (dual K)) (hu : u ∈ H) {i : ℕ} (hi : z i = -u⁻¹) (hR : RayGood K w z g) (hR' : RayGood K w z h)
    (hX : ArmGood' C K w u b z s g X) (hY : ArmGood' C K w u b z s h Y) {U : Window} (hU : -u⁻¹ ∈ points U) (hs : outIn K U g = outIn K U h) :
    ∃ t ∈ I, ∃ t' ∈ I, X.part 0 t = Y.part 0 t' ∧ X.run t ≠ X.run 0 := by
  have hv : -u⁻¹ ∈ H := N57_2Fin.neg_inv_mem hu
  have hG := hR.good i s
  have hG' := hR'.good i s
  rw [hi] at hG hG'
  obtain ⟨t, ht, t', ht', e1, e2⟩ := start_twin hk (N47_2Fin.outerSteps_valid K w) hv U.isOpen hU hs hG hG'
  have hst : ∀ g : HField, (outwardArrival K w u (s.θ + π) g).stem = halfPath (dual K) s.θ (w.outerSteps K) (-u⁻¹) (centeredOut (dual K) g) := fun g => by
    show halfPath (dual K) (s.θ + π - π) (w.outerSteps K) (-u⁻¹) (centeredOut (dual K) g) = _
    rw [add_sub_cancel_right]
  have hTX := N15_4Fin.ft_mem (frontier half) X
  have hTY := N15_4Fin.ft_mem (frontier half) Y
  refine ⟨X.firstTime (frontier half) * t, ⟨mul_nonneg hTX.1 ht.1, (mul_le_of_le_one_right hTX.1 ht.2).trans hTX.2⟩, Y.firstTime (frontier half) * t',
    ⟨mul_nonneg hTY.1 ht'.1, (mul_le_of_le_one_right hTY.1 ht'.2).trans hTY.2⟩, ?_, fun e => e2 ?_⟩
  · rw [← through_part X _ ht, ← through_part Y _ ht', hX.stem, hY.stem, hst, hst]; exact e1
  · have h1 : ∀ r ∈ I, (X.through (frontier half)).run r = X.run (X.firstTime (frontier half) * r) := fun r hr => N48_3Fin.part_run X hTX hr
    rw [hX.stem, hst] at h1
    rw [h1 t ht, h1 0 ⟨le_rfl, zero_le_one⟩, mul_zero]; exact e

/-- **Equal starts up to the exit.** -/
theorem through_same {F : Set Sph} {t t' : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (ht' : t' ∈ Ioc (0 : ℝ) 1) (e : X.part 0 t = Y.part 0 t') (hF : IsClosed F)
    (h : X.run t ∈ F) : X.through F = Y.through F := by
  have h1 := (head_iff (Ioc_subset_Icc_self ht) (Ioc_subset_Icc_self ht')).1 e
  -- the first time of `X`
  obtain ⟨τ, hτ, hτF, hmin⟩ : ∃ τ ∈ Icc (0 : ℝ) t, X.run τ ∈ F ∧ ∀ r ∈ Ico 0 τ, X.run r ∉ F := by
    have hK : IsCompact (Icc (0 : ℝ) t ∩ X.run ⁻¹' F) := isCompact_Icc.inter_right (hF.preimage (N17_2Window.continuous_run X))
    obtain ⟨τ, h2, h3⟩ := hK.exists_isLeast ⟨t, ⟨ht.1.le, le_rfl⟩, h⟩
    exact ⟨τ, h2.1, h2.2, fun r hr h4 => absurd (h3 ⟨⟨hr.1, hr.2.le.trans h2.1.2⟩, h4⟩) (not_le.2 hr.2)⟩
  have hx : ∀ r ∈ Icc (0 : ℝ) t, r / t ∈ I := fun r hr => ⟨div_nonneg hr.1 ht.1.le, (div_le_one ht.1).2 hr.2⟩
  have h2 : ∀ r ∈ Icc (0 : ℝ) t, X.run r = Y.run (t' / t * r) := fun r hr => by
    have := h1 (r / t) (hx r hr)
    rwa [mul_div_cancel₀ _ ht.1.ne', show t' * (r / t) = t' / t * r by ring] at this
  have hc : 0 < t' / t := div_pos ht'.1 ht.1
  have hm : ∀ r ∈ Icc (0 : ℝ) t, t' / t * r ∈ I := fun r hr => by
    have := hx r hr
    rw [show t' / t * r = t' * (r / t) by ring]
    exact ⟨mul_nonneg ht'.1.le this.1, (mul_le_of_le_one_right ht'.1.le this.2).trans ht'.2⟩
  have a1 : X.firstTime F = τ := N47_4Fin.firstTime_eq ⟨hτ.1, hτ.2.trans ht.2⟩ hτF hmin
  have a2 : Y.firstTime F = t' / t * τ := N47_4Fin.firstTime_eq (hm τ hτ) (by rw [← h2 τ hτ]; exact hτF) fun r hr h3 => by
    have h4 : r / (t' / t) ∈ Ico 0 τ := ⟨div_nonneg hr.1 hc.le, (div_lt_iff₀ hc).2 (by rw [mul_comm]; exact hr.2)⟩
    have h5 := h2 _ ⟨h4.1, h4.2.le.trans hτ.2⟩
    rw [mul_div_cancel₀ _ hc.ne'] at h5
    exact hmin _ h4 (h5 ▸ h3)
  show X.part 0 (X.firstTime F) = Y.part 0 (Y.firstTime F)
  rw [a1, a2]
  refine (head_iff ⟨hτ.1, hτ.2.trans ht.2⟩ (hm τ hτ)).2 fun r hr => ?_
  rw [h2 (τ * r) ⟨mul_nonneg hτ.1 hr.1, (mul_le_of_le_one_right hτ.1 hr.2).trans hτ.2⟩, mul_assoc]

theorem twinStep : TwinStep' := by
  intro K hK
  have hk := N47_2Fin.dual_flowing hK.1
  obtain ⟨C, hC, G, Q, E, hL⟩ := exists_loaded hk.1
  refine ⟨C, hC, fun w u b z s g h X Y hu hz ⟨i, hi⟩ hR hR' hX hY U hU hs => ?_⟩
  have hzH : ∀ i, z i ∈ H := fun i => hz.1 ⟨i, rfl⟩
  obtain ⟨t₀, ht₀, t₀', ht₀', e0, hne⟩ := arm_start hk hu hi hR hR' hX hY hU hs
  have hl : ∀ i, ∀ τ ∈ Lv (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) h), LocArc (Xr (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) h)) τ :=
    fun i => locArc_fine (hR'.good i s)
  have hlen : ∀ {Z : Curve}, Z.start = pt (-u⁻¹) → Z.finish = pole → 0 < N1_1.Lc Z := fun {Z} h1 h2 => N1_1.Lc_pos_of_ne fun e =>
    OnePoint.coe_ne_infty (-u⁻¹) (h1.symm.trans (e.trans h2))
  obtain ⟨t, ht, t', ht', -, e1, hend⟩ := go_far (P := fun t => X.run t ∈ onSphere U) ht₀ ht₀' e0 hne fun t ht t' ht' _ e hP => by
    obtain ⟨p, hp, hpe⟩ := hP
    have hrun : X.run t = Y.run t' := by simpa using (head_iff (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self ht')).1 e 1 ⟨zero_le_one, le_rfl⟩
    rcases N7_3Fin.closed_cases (hX.sub (mem_image_of_mem _ (Ioo_subset_Icc_self ht))) with h1 | h1 | ⟨y, hy⟩
    · exact go_ride hR' hl ht ht' h1 e (rides_twin hzH hR hR' U.isOpen hs (hX.ride t ht h1) hpe.symm hp) (hY.ride t' ht' (hrun ▸ h1))
    · exact absurd (hpe.trans h1) (OnePoint.coe_ne_infty p)
    · have hyO : (y : ℂ) ∈ points U := by rw [show (y : ℂ) = p from OnePoint.coe_injective (hy.symm.trans hpe.symm)]; exact hp
      exact real_go hk hL U.isOpen hs hyO (hlen hX.start hX.finish) (hlen hY.start hY.finish) (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self ht')
        ⟨0, ⟨le_rfl, ht.1⟩, 0, ⟨le_rfl, ht'.1⟩, e⟩ (hX.real t ht y hy) (hY.real t' ht' y (hrun ▸ hy))
  have hrun : X.run t = Y.run t' := by simpa using (head_iff (Ioc_subset_Icc_self ht) (Ioc_subset_Icc_self ht')).1 e1 1 ⟨zero_le_one, le_rfl⟩
  have hpole : pole ∈ (onSphere U)ᶜ := fun ⟨p, _, hp⟩ => OnePoint.coe_ne_infty p hp
  refine through_same ht ht' e1 (not_closed U) ?_
  rcases hend with h1 | h1 | h1
  · rw [h1, show X.run 1 = pole from hX.finish]; exact hpole
  · rw [hrun, h1, show Y.run 1 = pole from hY.finish]; exact hpole
  · exact h1

end IGBlueprint.Lib.N65_4Fin
