import IGBlueprint.Lib.N11_4Track
import IGBlueprint.Lib.N11_3FinGeo
import IGBlueprint.Lib.N47_3FinLim
import IGBlueprint.Lib.N17_2

/-!
# Node 11.4: limits of parts of converging curves

A curve close to `m` can be written on the clock of `m`, and parts of curves which converge to `m` have a
subsequence which converges to a part of `m`.  Hence the parts of the members of a compact family have
compact closure and their limits are parts of members.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4S
open IGBlueprint IGBlueprint.Lib
attribute [local irreducible] sdist
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

local notation "I" => unitInterval

theorem dist_ofFun_le {P Q : ℝ → Sph} (hP : ContinuousOn P I) (hQ : ContinuousOn Q I) {c : ℝ}
    (h : ∀ x ∈ I, sdist (P x) (Q x) ≤ c) : dist (Curve.ofFun P) (Curve.ofFun Q) ≤ c := by
  let p : RawCurve := ⟨fun u => P u, hP.domRestrict⟩
  let q : RawCurve := ⟨fun u => Q u, hQ.domRestrict⟩
  rw [N1_2.ofFun_eq_ofRaw (q := p) (fun _ => rfl), N1_2.ofFun_eq_ofRaw (q := q) (fun _ => rfl),
    CurveBorel.dist_ofRaw]
  refine IGBlueprint.Lib.matchCost_le p q (OrderIso.refl _) c fun u => ?_
  exact h u u.2

/-- A curve close to `m`, on the clock of `m`. -/
theorem exists_clock_near {d m : Curve} {η : ℝ} (h : dist d m < η) :
    ∃ φ : ℝ → ℝ, StrictMonoOn φ I ∧ ContinuousOn φ I ∧ MapsTo φ I I ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
      (∀ x ∈ I, sdist (d.run (φ x)) (m.run x) < η) ∧
      Curve.ofFun (fun x => d.run (φ x)) = d := by
  obtain ⟨e, he⟩ := N11_4Tr.exists_matching h
  set φ : ℝ → ℝ := fun x => (e.symm (projIcc (0 : ℝ) 1 zero_le_one x) : ℝ) with hφ
  have hval : ∀ (x : ℝ) (hx : x ∈ I), φ x = (e.symm ⟨x, hx⟩ : ℝ) := by
    intro x hx
    change (e.symm (projIcc (0 : ℝ) 1 zero_le_one x) : ℝ) = _
    rw [projIcc_of_mem zero_le_one hx]
  have hc : ContinuousOn φ I := (continuous_subtype_val.comp
    (e.symm.continuous.comp continuous_projIcc)).continuousOn
  have h0 : φ 0 = 0 := by
    rw [hval 0 N11_3Fin.I0]
    have : e.symm ⟨0, N11_3Fin.I0⟩ = ⊥ := by
      rw [show (⟨0, N11_3Fin.I0⟩ : I) = ⊥ from rfl, e.symm.map_bot]
    rw [this]
    rfl
  have h1 : φ 1 = 1 := by
    rw [hval 1 N11_3Fin.I1]
    have : e.symm ⟨1, N11_3Fin.I1⟩ = ⊤ := by
      rw [show (⟨1, N11_3Fin.I1⟩ : I) = ⊤ from rfl, e.symm.map_top]
    rw [this]
    rfl
  have hm : StrictMonoOn φ I := by
    intro x hx y hy hxy
    rw [hval x hx, hval y hy]
    exact e.symm.strictMono (show (⟨x, hx⟩ : I) < ⟨y, hy⟩ from hxy)
  have hI : MapsTo φ I I := fun x _ => (e.symm _).2
  have hrun : ∀ u : I, d.run (u : ℝ) = d.rep u := fun u => by
    unfold Curve.run
    rw [dite_eq_left u.2]
  have hmrun : ∀ u : I, m.run (u : ℝ) = m.rep u := fun u => by
    unfold Curve.run
    rw [dite_eq_left u.2]
  refine ⟨φ, hm, hc, hI, h0, h1, fun x hx => ?_, ?_⟩
  · rw [hval x hx, hrun, hmrun ⟨x, hx⟩]
    have := he (e.symm ⟨x, hx⟩)
    rwa [e.apply_symm_apply] at this
  · exact (N5_2.ofFun_comp (N11_3Fin.run_cont d) hI hc hm.monotoneOn h0 h1).trans
      (N42_1Fin.ofFun_run d)

/-- Parts of converging curves have a subsequence which converges to a part of the limit. -/
theorem tendsto_sub {m : ℕ → Curve} {m0 : Curve} (h : Tendsto m atTop (𝓝 m0)) (a b : ℕ → ℝ)
    (ha : ∀ n, a n ∈ I) (hb : ∀ n, b n ∈ I) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ a0 ∈ I, ∃ b0 ∈ I,
      Tendsto (fun n => (m (k n)).part (a (k n)) (b (k n))) atTop (𝓝 (m0.part a0 b0)) ∧
      Tendsto (fun n => (m (k n)).run (a (k n))) atTop (𝓝 (m0.run a0)) ∧
      Tendsto (fun n => (m (k n)).run (b (k n))) atTop (𝓝 (m0.run b0)) ∧
      ((∀ n, a n ≤ b n) → a0 ≤ b0) := by
  set η : ℕ → ℝ := fun n => dist (m n) m0 + 1 / (n + 1) with hη
  have hη0 : Tendsto η atTop (𝓝 0) := by
    have := (tendsto_iff_dist_tendsto_zero.1 h).add tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [add_zero] at this
  have hex : ∀ n, ∃ φ : ℝ → ℝ, StrictMonoOn φ I ∧ ContinuousOn φ I ∧ MapsTo φ I I ∧ φ 0 = 0 ∧
      φ 1 = 1 ∧ (∀ x ∈ I, sdist ((m n).run (φ x)) (m0.run x) < η n) ∧
      Curve.ofFun (fun x => (m n).run (φ x)) = m n := fun n =>
    exists_clock_near (lt_add_of_pos_right _ (by positivity))
  choose φ hm hc hI h0 h1 hclose hof using hex
  have hsurj : ∀ n, ∀ y ∈ I, ∃ x ∈ I, φ n x = y := by
    intro n y hy
    exact intermediate_value_Icc (zero_le_one' ℝ) (hc n)
      (show y ∈ Icc (φ n 0) (φ n 1) by rw [h0, h1]; exact hy)
  choose a' ha' hae using fun n => hsurj n (a n) (ha n)
  choose b' hb' hbe using fun n => hsurj n (b n) (hb n)
  obtain ⟨⟨a0, b0⟩, h00, k, hk, hlim⟩ :=
    (isCompact_Icc.prod isCompact_Icc : IsCompact (I ×ˢ I)).tendsto_subseq
      (x := fun n => (a' n, b' n)) fun n => ⟨ha' n, hb' n⟩
  have hla : Tendsto (fun n => a' (k n)) atTop (𝓝 a0) := (continuous_fst.tendsto _).comp hlim
  have hlb : Tendsto (fun n => b' (k n)) atTop (𝓝 b0) := (continuous_snd.tendsto _).comp hlim
  have hηk : Tendsto (fun n => η (k n)) atTop (𝓝 0) := hη0.comp hk.tendsto_atTop
  have hrc := N11_3Fin.run_cont m0
  have hFc : ∀ n, ContinuousOn (fun x => (m n).run (φ n x)) I := fun n =>
    (N11_3Fin.run_cont (m n)).comp (hc n) (hI n)
  have hpart : ∀ n, (m n).part (a n) (b n) =
      N11_3Fin.seg (fun x => (m n).run (φ n x)) (a' n) (b' n) := by
    intro n
    have h6 := N11_3Fin.part_seg (G := fun x => (m n).run (φ n x)) (φ := φ n) (hm n).monotoneOn
      (hc n) (hI n) (fun s _ => by rw [hof n]) (ha' n) (hb' n)
    rwa [hof n, hae, hbe] at h6
  -- the points
  have hpt : ∀ (c' : ℕ → ℝ) (c0 : ℝ), (∀ n, c' n ∈ I) → c0 ∈ I →
      Tendsto (fun n => c' (k n)) atTop (𝓝 c0) →
      Tendsto (fun n => (m (k n)).run (φ (k n) (c' (k n)))) atTop (𝓝 (m0.run c0)) := by
    intro c' c0 hc' hc0 hl
    have h2 : Tendsto (fun n => m0.run (c' (k n))) atTop (𝓝 (m0.run c0)) :=
      (hrc c0 hc0).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hl, Eventually.of_forall fun n => hc' _⟩)
    rw [tendsto_iff_dist_tendsto_zero] at h2 ⊢
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (by simpa using hηk.add h2)
    refine (dist_triangle _ (m0.run (c' (k n))) _).trans (add_le_add ?_ le_rfl)
    exact (CurveBorel.dist_le_sdist _ _).trans (hclose (k n) _ (hc' _)).le
  refine ⟨k, hk, a0, h00.1, b0, h00.2, ?_, ?_, ?_, fun hab => ?_⟩
  · have h2 : Tendsto (fun n => m0.part (a' (k n)) (b' (k n))) atTop (𝓝 (m0.part a0 b0)) :=
      N47_3Fin.tendsto_parts m0 hla hlb
    rw [tendsto_iff_dist_tendsto_zero] at h2 ⊢
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (by simpa using hηk.add h2)
    refine (dist_triangle _ (m0.part (a' (k n)) (b' (k n))) _).trans (add_le_add ?_ le_rfl)
    rw [hpart]
    refine dist_ofFun_le (N11_3Fin.seg_cont (hFc _) (ha' _) (hb' _))
      (N11_3Fin.seg_cont hrc (ha' _) (hb' _)) fun x hx => ?_
    exact (hclose (k n) _ (N11_3Fin.mid_mem (ha' _) (hb' _) hx)).le
  · simp only [← fun n => hae (k n)]
    exact hpt a' a0 ha' h00.1 hla
  · simp only [← fun n => hbe (k n)]
    exact hpt b' b0 hb' h00.2 hlb
  · refine le_of_tendsto_of_tendsto' hla hlb fun n => ?_
    exact ((hm (k n)).le_iff_le (ha' _) (hb' _)).1 (by rw [hae, hbe]; exact hab _)

end IGBlueprint.Lib.N11_4S
