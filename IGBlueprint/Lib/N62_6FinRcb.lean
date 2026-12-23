import IGBlueprint.Lib.N62_5FinSea
import IGBlueprint.Lib.N62_7FinCrv

/-!
# Node 62.6: the stem as a wall

`west_bank`: in the coordinate at the western corner, a short interval on the negative axis is mapped onto a piece of the stem, in the direction of the stem.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_2Fin (Hyd)
open IGBlueprint.Lib.N62_5Fin (whole_of suffix_clock pth)
open IGBlueprint.Lib.N43_3Fin (whl whl_mid)
open IGBlueprint.Lib.N25_6Fin (Alive)

variable {z : ℂ} {γ : Ray} {c : Curve} {x l r p R' y k θ : ℝ} {Ψ : SphereMap}

/-- **The bank is a piece of the stem.** -/
theorem west_bank (h : Hyd z γ c x l r) (hb : ((linePiece p l).map c.hydroChart).suffixOf c) (hR0 : 0 < R') (hR : 1 / R' ≤ p - l)
    (hΨ : ∀ y : ℝ, R' < -y → Ψ (realPt y) = c.hydroChart (realPt (l - y⁻¹))) (hi : InjOn (fun y : ℝ => Ψ (realPt y)) (Iio (-R'))) (hy : R' < -y) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∃ u ∈ (Passage.ray hWin z γ k θ).I, ∃ v ∈ (Passage.ray hWin z γ k θ).I, u < v ∧ Icc u v ⊆ (Passage.ray hWin z γ k θ).I ∧
      InjOn (Passage.ray hWin z γ k θ).pos (Icc u v) ∧ Curve.ofFun (fun s : ℝ => Ψ (realPt (y + δ - 2 * δ * s))) = (Passage.ray hWin z γ k θ).piece u v := by
  obtain ⟨φ, E, hW⟩ := whole_of h.wlk
  obtain ⟨σ, s1, s2, s3, -, s5⟩ := suffix_clock h hW hb
  have hr := h.lnd
  have hpl : 0 < p - l := lt_of_lt_of_le (by positivity) hR
  set P := Passage.ray hWin z γ k θ with hP
  have hPI : P.I = Alive (around hWin z) γ := rfl
  have hPp : ∀ t ∈ P.I, P.pos t = N43_1Fin.pos hWin z γ t := fun t ht => N43_1Fin.ray_pos_eq hr.fine ht
  -- the place on the bank
  let m : ℝ → ℝ := fun η => 1 + η⁻¹ / (p - l)
  have hinv : ∀ η ∈ Iio (-R'), -(p - l) < η⁻¹ ∧ η⁻¹ < 0 := fun η hη => by
    have h0 : R' < -η := by linarith [show η < -R' from hη]
    have h1 : (-η)⁻¹ < 1 / R' := by rw [one_div]; exact inv_strictAnti₀ hR0 h0
    have h2 : 0 < (-η)⁻¹ := inv_pos.2 (by linarith)
    rw [inv_neg] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hm : MapsTo m (Iio (-R')) (Ioo 0 1) := fun η hη => by
    obtain ⟨h1, h2⟩ := hinv η hη
    have h3 : -1 < η⁻¹ / (p - l) := by rw [lt_div_iff₀ hpl]; linarith
    have h4 : η⁻¹ / (p - l) < 0 := div_neg_of_neg_of_pos h2 hpl
    exact ⟨by show 0 < 1 + _; linarith, by show 1 + _ < 1; linarith⟩
  have hma : AntitoneOn m (Iio (-R')) := fun a ha b hb hab => by
    have hb0 : b < 0 := (show b < -R' from hb).trans (by linarith)
    have : b⁻¹ ≤ a⁻¹ := by rw [inv_le_inv_of_neg hb0 (hab.trans_lt hb0)]; exact hab
    show 1 + _ ≤ 1 + _
    gcongr
  have hmc : ContinuousOn m (Iio (-R')) := by
    refine continuousOn_const.add (ContinuousOn.div_const (continuousOn_id.inv₀ fun η hη h0 => ?_) _)
    have h1 : η < -R' := hη
    rw [show η = 0 from h0] at h1; linarith
  have hS : ∀ η ∈ Iio (-R'), Ψ (realPt η) = whl z (N43_1Fin.pos hWin z γ) (realPt x) φ (σ (m η)) := fun η hη => by
    rw [hΨ η (by linarith [show η < -R' from hη]), ← s5 _ (Ioo_subset_Icc_self (hm hη))]
    show _ = c.hydroChart (realPt (p + m η * (l - p)))
    congr 2
    show l - η⁻¹ = p + (1 + η⁻¹ / (p - l)) * (l - p)
    field_simp; ring
  have hSa : StrictAntiOn (fun η => σ (m η)) (Iio (-R')) := fun a ha b hb hab =>
    lt_of_le_of_ne (s1 (Ioo_subset_Icc_self (hm hb)) (Ioo_subset_Icc_self (hm ha)) (hma ha hb hab.le)) fun e => hab.ne (hi ha hb (by
      show Ψ _ = Ψ _
      rw [hS a ha, hS b hb]; exact congrArg _ e.symm))
  have hSm : MapsTo (fun η => σ (m η)) (Iio (-R')) (Ioo 0 1) := fun η hη => by
    obtain ⟨η', h1, h2⟩ := exists_between (show η < -R' from hη)
    have h3 : η - 1 ∈ Iio (-R') := by show η - 1 < -R'; linarith [show η < -R' from hη]
    exact ⟨(s3 (Ioo_subset_Icc_self (hm h2))).1.trans_lt (hSa hη h2 h1), (hSa h3 hη (by linarith)).trans_le (s3 (Ioo_subset_Icc_self (hm h3))).2⟩
  let T : ℝ → ℝ := fun η => φ (σ (m η))
  have hTa : StrictAntiOn T (Iio (-R')) := fun a ha b hb hab => hW.clk.mono (hSm hb) (hSm ha) (hSa ha hb hab)
  have hTI : ∀ η ∈ Iio (-R'), T η ∈ P.I := fun η hη => hW.clk.maps (hSm hη)
  have hTc : ContinuousOn T (Iio (-R')) := hW.clk.cont.comp (s2.comp hmc fun η hη => Ioo_subset_Icc_self (hm hη)) hSm
  have hTp : ∀ η ∈ Iio (-R'), Ψ (realPt η) = pt (P.pos (T η)) := fun η hη => by rw [hS η hη, whl_mid (hSm hη), hPp _ (hTI η hη)]
  refine ⟨-R' - y, by linarith, fun δ hδ => ?_⟩
  have hη : ∀ s ∈ Icc (0:ℝ) 1, y + δ - 2 * δ * s ∈ Iio (-R') := fun s hs => by
    show y + δ - 2 * δ * s < -R'
    nlinarith [hδ.1, hδ.2, hs.1]
  let t : ℝ → ℝ := fun s => T (y + δ - 2 * δ * s)
  have htm : StrictMonoOn t (Icc 0 1) := fun a ha b hb hab => hTa (hη b hb) (hη a ha) (by nlinarith [hδ.1])
  have htc : ContinuousOn t (Icc 0 1) := hTc.comp (by fun_prop) hη
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have huv : t 0 < t 1 := htm h01 h11 one_pos
  have hsub : Icc (t 0) (t 1) ⊆ P.I := fun a ha => N28_2Fin.low_alive (hTI _ (hη 1 h11)) ha.2
  have hsur : ∀ a ∈ Icc (t 0) (t 1), ∃ s ∈ Icc (0:ℝ) 1, t s = a := fun a ha => intermediate_value_Icc zero_le_one htc ha
  have hpc : ContinuousOn P.pos (Icc (t 0) (t 1)) := (hr.path.cont.mono hsub).congr fun a ha => hPp a (hsub ha)
  refine ⟨t 0, hTI _ (hη 0 h01), t 1, hTI _ (hη 1 h11), huv, hsub, fun a ha b hb e => ?_, ?_⟩
  · obtain ⟨s, hs, rfl⟩ := hsur a ha
    obtain ⟨s', hs', rfl⟩ := hsur b hb
    have h1 := hi (hη s hs) (hη s' hs') (by
      show Ψ _ = Ψ _
      rw [hTp _ (hη s hs), hTp _ (hη s' hs')]; exact congrArg pt e)
    exact congrArg T h1
  · have hd : 0 < t 1 - t 0 := by linarith
    refine N62_7Fin.ofFun_reparam (φ := fun s => (t s - t 0) / (t 1 - t 0)) ?_ ⟨fun a ha b hb hab => ?_, fun s hs => ?_, fun a ha => ?_⟩ fun s hs => ?_
    · refine OnePoint.continuous_coe.comp_continuousOn (hpc.comp (by fun_prop) fun s hs => ⟨?_, ?_⟩)
      · show t 0 ≤ t 0 + (t 1 - t 0) * s
        nlinarith [hs.1]
      · show t 0 + (t 1 - t 0) * s ≤ t 1
        nlinarith [hs.2]
    · have := htm.monotoneOn ha hb hab
      show (t a - t 0) / _ ≤ (t b - t 0) / _
      gcongr
    · have h1 := htm.monotoneOn h01 hs hs.1
      have h2 := htm.monotoneOn hs h11 hs.2
      exact ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
    · obtain ⟨s, hs, e⟩ := hsur (t 0 + (t 1 - t 0) * a) ⟨by nlinarith [ha.1], by nlinarith [ha.2]⟩
      refine ⟨s, hs, ?_⟩
      show (t s - t 0) / (t 1 - t 0) = a
      rw [e, add_sub_cancel_left, mul_div_cancel_left₀ _ hd.ne']
    · show pt (P.pos (t 0 + (t 1 - t 0) * ((t s - t 0) / (t 1 - t 0)))) = Ψ _
      rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel, hTp _ (hη s hs)]

end IGBlueprint.Lib.N62_6Fin
