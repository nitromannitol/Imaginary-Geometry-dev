import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.Linarith

/-!
# `LiftShift` of 78.1: two lifts of one path

The strip `0 ≤ re z < M` is read by `g`, which has the period `T i`. Inside it is one to one up to the period. The edge `re z = 0` is read along the two banks of a stub `S`:
the height `u ∈ [f - T, f]` is the time `μ u` of the stub, `μ` goes up to the tip at `d` and down again. The stub does not retrace. Then two simple lifts of one path which
does not come back to the two ends of the stub differ by one whole number of periods.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_LshFin

variable {E : Type} {g : ℂ → E} {S : ℝ → E} {μ : ℝ → ℝ} {T d f M : ℝ}

/-- The reading of the strip and of the two banks of the stub. -/
structure Banks (g : ℂ → E) (S : ℝ → E) (μ : ℝ → ℝ) (T d f M : ℝ) : Prop where
  pos : 0 < T
  low : f - T < d
  high : d < f
  per : ∀ (n : ℤ) (z : ℂ), g (z + (n * T : ℝ) * Complex.I) = g z
  inside : ∀ z w : ℂ, 0 < z.re → z.re < M → 0 ≤ w.re → w.re < M → g z = g w → ∃ n : ℤ, w = z + (n * T : ℝ) * Complex.I
  cont : ContinuousOn μ (Icc (f - T) f)
  mono : MonotoneOn μ (Icc (f - T) d)
  anti : AntitoneOn μ (Icc d f)
  tip : μ d = 1
  mem : ∀ u ∈ Icc (f - T) f, μ u ∈ Icc (0 : ℝ) 1 ∧ g (u * Complex.I) = S (μ u)
  mark : μ f = μ (f - T) → μ f = 0
  arc : ∀ u v : ℝ, u < v → ¬ ∀ w ∈ Icc u v, g (w * Complex.I) = g (u * Complex.I)
  ret : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ¬ S '' Icc a b ⊆ S '' Icc 0 a

namespace Banks

variable (H : Banks g S μ T d f M)
include H

/-- Two different heights with one time are on different banks. -/
theorem sides {u v : ℝ} (hu : u ∈ Icc (f - T) f) (hv : v ∈ Icc (f - T) f) (huv : u < v) (e : μ u = μ v) : u ≤ d ∧ d ≤ v := by
  have key : ∀ w ∈ Icc u v, w ∈ Icc (f - T) f := fun w hw => ⟨hu.1.trans hw.1, hw.2.trans hv.2⟩
  constructor
  · by_contra hn
    have hn := not_le.1 hn
    refine H.arc u v huv fun w hw => ?_
    have h1 : ∀ w ∈ Icc u v, w ∈ Icc d f := fun w hw => ⟨hn.le.trans hw.1, hw.2.trans hv.2⟩
    have h2 := H.anti (h1 u ⟨le_rfl, huv.le⟩) (h1 w hw) hw.1
    have h3 := H.anti (h1 w hw) (h1 v ⟨huv.le, le_rfl⟩) hw.2
    rw [(H.mem w (key w hw)).2, (H.mem u hu).2, le_antisymm h2 (e ▸ h3)]
  · by_contra hn
    have hn := not_le.1 hn
    refine H.arc u v huv fun w hw => ?_
    have h1 : ∀ w ∈ Icc u v, w ∈ Icc (f - T) d := fun w hw => ⟨hu.1.trans hw.1, hw.2.trans hn.le⟩
    have h2 := H.mono (h1 u ⟨le_rfl, huv.le⟩) (h1 w hw) hw.1
    have h3 := H.mono (h1 w hw) (h1 v ⟨huv.le, le_rfl⟩) hw.2
    rw [(H.mem w (key w hw)).2, (H.mem u hu).2, le_antisymm (e ▸ h3) h2]

/-- If the time on one lift is behind the time on the other one, the stub retraces. -/
theorem no_gap {l r c : ℝ} (hlr : l < r) {u v : ℝ → ℝ} (hv : ContinuousOn v (Icc l r)) (hvi : InjOn v (Icc l r))
    (hu' : ∀ t ∈ Icc l r, u t ∈ Icc (f - T) f) (hv' : ∀ t ∈ Icc l r, v t ∈ Icc (f - T) f)
    (e : ∀ t ∈ Icc l r, g (u t * Complex.I) = g (v t * Complex.I)) (h1 : ∀ t ∈ Icc l r, μ (u t) ≤ c) (h2 : ∀ t ∈ Icc l r, c < μ (v t)) : False := by
  have hl : l ∈ Icc l r := ⟨le_rfl, hlr.le⟩
  have hr : r ∈ Icc l r := ⟨hlr.le, le_rfl⟩
  have hc : ContinuousOn (fun t => μ (v t)) (Icc l r) := H.cont.comp hv hv'
  -- the time is not constant
  obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ : ∃ t₁ ∈ Icc l r, ∃ t₂ ∈ Icc l r, μ (v t₁) < μ (v t₂) := by
    by_contra hn
    push Not at hn
    have hconst : ∀ t ∈ Icc l r, ∀ t' ∈ Icc l r, μ (v t) = μ (v t') := fun t ht t' ht' => le_antisymm (hn t' ht' t ht) (hn t ht t' ht')
    have harc : ∀ a ∈ Icc l r, ∀ b ∈ Icc l r, v a < v b → False := fun a ha b hb hab => by
      refine H.arc (v a) (v b) hab fun w hw => ?_
      have h3 : (v '' Icc l r).OrdConnected := (isPreconnected_Icc.image v hv).ordConnected
      obtain ⟨t, ht, rfl⟩ := h3.out ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ hw
      rw [(H.mem _ (hv' t ht)).2, (H.mem _ (hv' a ha)).2, hconst t ht a ha]
    rcases lt_or_gt_of_ne (hvi.ne hl hr hlr.ne) with h | h
    · exact harc l hl r hr h
    · exact harc r hr l hl h
  refine H.ret _ _ (H.mem _ (hv' t₁ ht₁)).1.1 hne (H.mem _ (hv' t₂ ht₂)).1.2 ?_
  rintro _ ⟨m, hm, rfl⟩
  have h3 : ((fun t => μ (v t)) '' Icc l r).OrdConnected := (isPreconnected_Icc.image _ hc).ordConnected
  obtain ⟨t, ht, rfl⟩ := h3.out ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, rfl⟩ hm
  refine ⟨μ (u t), ⟨(H.mem _ (hu' t ht)).1.1, (h1 t ht).trans (h2 t₁ ht₁).le⟩, ?_⟩
  show S (μ (u t)) = S (μ (v t))
  rw [← (H.mem _ (hu' t ht)).2, ← (H.mem _ (hv' t ht)).2, e t ht]

/-- A height which is not at the mark lies inside one period. -/
theorem period {y : ℝ} (h : y ∉ range fun n : ℤ => f + n * T) : ∃ p : ℤ, y - p * T ∈ Ioo (f - T) f := by
  have hT := H.pos
  refine ⟨⌈(y - f) / T⌉, ?_⟩
  have h1 := Int.ceil_lt_add_one ((y - f) / T)
  have h2 := Int.le_ceil ((y - f) / T)
  have h3 : (⌈(y - f) / T⌉ : ℝ) * T < y - f + T := by
    have := mul_lt_mul_of_pos_right h1 hT
    rwa [add_mul, one_mul, div_mul_cancel₀ _ hT.ne'] at this
  have h4 : y - f ≤ (⌈(y - f) / T⌉ : ℝ) * T := by
    have := mul_le_mul_of_nonneg_right h2 hT.le
    rwa [div_mul_cancel₀ _ hT.ne'] at this
  refine ⟨by linarith, lt_of_le_of_ne (by linarith) fun e => h ⟨⌈(y - f) / T⌉, by show f + _ = y; linarith⟩⟩

theorem shift_eq (n : ℤ) (y : ℝ) : g (((y - n * T : ℝ) : ℂ) * Complex.I) = g (y * Complex.I) := by
  rw [← H.per n]; congr 1; push_cast; ring

/-- **On an interval of contacts there is a moment at which the two lifts are on the two banks at one time of the stub.** -/
theorem facing {l r : ℝ} (hlr : l < r) {y y' : ℝ → ℝ} (hy : ContinuousOn y (Ioo l r)) (hy' : ContinuousOn y' (Ioo l r)) (hi : InjOn y (Ioo l r))
    (hi' : InjOn y' (Ioo l r)) (e : ∀ t ∈ Ioo l r, g (y t * Complex.I) = g (y' t * Complex.I)) :
    ∃ t ∈ Ioo l r, ∃ p q : ℤ, y t - p * T ∈ Icc (f - T) f ∧ y' t - q * T ∈ Icc (f - T) f ∧ μ (y t - p * T) = μ (y' t - q * T) := by
  have hcount : ∀ {w : ℝ → ℝ}, InjOn w (Ioo l r) → (Ioo l r ∩ w ⁻¹' range fun n : ℤ => f + n * T).Countable := fun {w} hw =>
    MapsTo.countable_of_injOn (f := w) (fun t ht => ht.2) (hw.mono inter_subset_left) (countable_range _)
  obtain ⟨t, ht, htn⟩ : ∃ t ∈ Ioo l r, t ∉ (Ioo l r ∩ y ⁻¹' range fun n : ℤ => f + n * T) ∪ (Ioo l r ∩ y' ⁻¹' range fun n : ℤ => f + n * T) := by
    by_contra hn
    push Not at hn
    exact (Cardinal.Real.Ioo_countable_iff.not.2 (not_le.2 hlr)) (((hcount hi).union (hcount hi')).mono hn)
  rw [mem_union, not_or] at htn
  obtain ⟨p, hp⟩ := H.period fun h => htn.1 ⟨ht, h⟩
  obtain ⟨q, hq⟩ := H.period fun h => htn.2 ⟨ht, h⟩
  refine ⟨t, ht, p, q, Ioo_subset_Icc_self hp, Ioo_subset_Icc_self hq, ?_⟩
  by_contra hcon
  have hnt : Ioo l r ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  have c1 : ContinuousAt (fun t => y t - p * T) t := (hy.continuousAt hnt).sub continuousAt_const
  have c2 : ContinuousAt (fun t => y' t - q * T) t := (hy'.continuousAt hnt).sub continuousAt_const
  have m1 : ContinuousAt (fun t => μ (y t - p * T)) t := (H.cont.continuousAt (Icc_mem_nhds hp.1 hp.2)).comp (f := fun t => y t - p * T) c1
  have m2 : ContinuousAt (fun t => μ (y' t - q * T)) t := (H.cont.continuousAt (Icc_mem_nhds hq.1 hq.2)).comp (f := fun t => y' t - q * T) c2
  have hbase : ∀ᶠ w in 𝓝 t, w ∈ Ioo l r ∧ y w - p * T ∈ Icc (f - T) f ∧ y' w - q * T ∈ Icc (f - T) f :=
    (eventually_mem_nhds_iff.2 hnt).self_of_nhds |> fun h => (show ∀ᶠ w in 𝓝 t, w ∈ Ioo l r from h).and
      ((c1.eventually_mem (Icc_mem_nhds hp.1 hp.2)).and (c2.eventually_mem (Icc_mem_nhds hq.1 hq.2)))
  have eshift : ∀ w ∈ Ioo l r, g (((y w - p * T : ℝ) : ℂ) * Complex.I) = g (((y' w - q * T : ℝ) : ℂ) * Complex.I) := fun w hw => by
    rw [H.shift_eq, H.shift_eq, e w hw]
  have icc : ∀ {P : ℝ → Prop}, (∀ᶠ w in 𝓝 t, P w) → ∃ a b, a < b ∧ ∀ w ∈ Icc a b, P w := fun {P} h => by
    obtain ⟨ε, hε, hb⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h
    exact ⟨t - ε, t + ε, by linarith, fun w hw => hb (by rw [Real.closedBall_eq_Icc]; exact hw)⟩
  rcases lt_or_gt_of_ne hcon with h | h
  · obtain ⟨c, h1, h2⟩ := exists_between h
    obtain ⟨a, b, hab, hP⟩ := icc (hbase.and ((m1.eventually (gt_mem_nhds h1)).and (m2.eventually (lt_mem_nhds h2))))
    have hsub : Icc a b ⊆ Ioo l r := fun w hw => (hP w hw).1.1
    exact H.no_gap hab (u := fun w => y w - p * T) (v := fun w => y' w - q * T) ((hy'.mono hsub).sub continuousOn_const)
      (fun w hw w' hw' h => hi' (hsub hw) (hsub hw') (sub_left_inj.1 h)) (fun w hw => (hP w hw).1.2.1) (fun w hw => (hP w hw).1.2.2)
      (fun w hw => eshift w (hsub hw)) (fun w hw => (hP w hw).2.1.le) fun w hw => (hP w hw).2.2
  · obtain ⟨c, h1, h2⟩ := exists_between h
    obtain ⟨a, b, hab, hP⟩ := icc (hbase.and ((m1.eventually (lt_mem_nhds h2)).and (m2.eventually (gt_mem_nhds h1))))
    have hsub : Icc a b ⊆ Ioo l r := fun w hw => (hP w hw).1.1
    exact H.no_gap hab (u := fun w => y' w - q * T) (v := fun w => y w - p * T) ((hy.mono hsub).sub continuousOn_const)
      (fun w hw w' hw' h => hi (hsub hw) (hsub hw') (sub_left_inj.1 h)) (fun w hw => (hP w hw).1.2.2) (fun w hw => (hP w hw).1.2.1)
      (fun w hw => (eshift w (hsub hw)).symm) (fun w hw => (hP w hw).2.2.le) fun w hw => (hP w hw).2.1

/-- **Two heights over one point on the two banks, which come together, come together at the start of the stub or at the height of the tip.** -/
theorem meet {u v : ℝ} (hu : u ∈ Icc (f - T) d) (hv : v ∈ Icc d f) (e : μ u = μ v) {n : ℤ} (h : v = u + n * T) : μ v = 0 ∨ v = d := by
  have hT := H.pos
  have h1 : (0:ℝ) ≤ n * T := by linarith [hu.2, hv.1]
  have h2 : (n:ℝ) * T ≤ T := by linarith [hu.1, hv.2]
  have h3 : (0:ℝ) ≤ n := nonneg_of_mul_nonneg_left h1 hT
  have h4 : (n:ℝ) ≤ 1 := by by_contra hn; nlinarith
  have h5 : (0:ℤ) ≤ n := by exact_mod_cast h3
  have h6 : n ≤ 1 := by exact_mod_cast h4
  rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
  · right
    exact le_antisymm (by rw [h]; simpa using hu.2) hv.1
  · left
    have h7 : v = u + T := by rw [h]; simp
    have h8 : v = f := le_antisymm hv.2 (by linarith [hu.1])
    have h9 : u = f - T := by linarith
    rw [h8]; exact H.mark (by rw [← h9, ← h8]; exact e.symm)

end Banks

end IGBlueprint.Lib.N78_LshFin
