/-
Root file of a node that is not finished; not part of the library. It derives its last theorem from the
pieces stated here; the pieces carry `sorry`. HANDOVER-35.3-42.2.md says which of them are proved, and in
which module.
-/
import Lean
import IGBlueprint.Lib.N35_3MenuTurn

/-! Node 35.3, `chord_disk35` of `MenuRoot.lean`: the cut into pieces. Only the pieces
are stated; none is proved. `driver35`, `start35`, `cutExtend35`, `hullSmall35` are word for word those
of `AdvanceRoot.lean` (the disk-disk sub-root), here used for the branch to `u` only.

The derivation: a common cut is read on the radial branch to `u`, at some radial time `τ`. In the chart
of `u` the other target `∞` is the boundary point `1`; while the two targets are together a half disc
at `1` lies in the domain. Take a rational radial time `q ≤ τ`, a rational radius `ρ` and a rational
half disc at `1` which stays outside the cap of radius `ρ` at the tip in the chart at time `q`, with `q`
so near `τ` that everything removed between `q` and a time `q' > τ` lies in that cap. There the chordal
branch follows the radial one (`chordCapFollow35`, the only new piece about probability). The chordal
branch starts at `0` by `ae_paired_geom` (proved), so this needs no piece.

`n33_1` is not used. -/

set_option autoImplicit false

open Lean Elab Command in
/-- `#leftovers T`: every declaration under `T` that contains `sorry` itself, and every non-standard axiom. -/
elab "#leftovers " n:ident : command => do
  let env ← getEnv
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
  let mut seen : NameSet := ({} : NameSet).insert c
  let mut st : Array Name := #[c]
  let mut out : Array Name := #[]
  let mut blind : Array Name := #[]
  while !st.isEmpty do
    let m := st.back!
    st := st.pop
    let some ci := env.find? m | continue
    if let .axiomInfo _ := ci then
      unless [``propext, ``Classical.choice, ``Quot.sound, ``sorryAx].contains m do out := out.push m
    if let .thmInfo t := ci then
      if t.value.hasSyntheticSorry then blind := blind.push m
    let used := ci.getUsedConstantsAsSet
    if used.contains ``sorryAx then out := out.push m
    for u in used do
      unless seen.contains u do
        seen := seen.insert u
        st := st.push u
  logInfo m!"LEFTOVERS {c}: {out.size} open, {seen.size} constants seen\n{"\n".intercalate (out.toList.map toString)}\nERRORS {blind.toList}"

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

/-- The branch of a radial path towards `v`, cut at radial time `τ`. -/
noncomputable def radialCut35 (r : Radial) (v : ℂ) (τ : ℝ≥0) : Curve :=
  (Curve.ofFun fun s => pt (r.tip ((τ:ℝ)*s).toNNReal)).map (diskToHalf v)

/-- OPEN. The driver of the branch is continuous and starts at the angle of the seed.
4<K<6, 6≤K<8, K≥8: the radial law with a legal word has such paths for every `K`. -/
theorem driver35 (K : ℝ) (w : Word) (hK : 4 < K) (v : ℂ) (hv : v ∈ H)
    (hiv : interiorGraph K w v) :
    ∀ᵐ h ∂w.field K, Continuous (radialTarget K w v h).W ∧
      (radialTarget K w v h).W 0 = (w.circular K v).w := by
  sorry

/-- OPEN, deterministic. The branch starts at the seed. -/
theorem start35 (K : ℝ) (w : Word) (v : ℂ) (hv : v ∈ H) (r : Radial)
    (hr : r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0))
    (h0 : r.W 0 = (w.circular K v).w) :
    (r.path.map (diskToHalf v)).start = pt 0 := by
  sorry

/-- OPEN, deterministic. A later radial time is a strictly longer cut.
The same for every `K`: the conformal radius of the domain strictly decreases, so the trace grows,
also while the path runs over its own past or the boundary. -/
theorem cutExtend35 (r : Radial) (hr : r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0))
    (v : ℂ) (hv : v ∈ H) (τ τ' : ℝ≥0) (hτ : τ < τ') (t : ℝ) (ht : t ∈ unitInterval)
    (he : (r.path.map (diskToHalf v)).part 0 t = radialCut35 r v τ) :
    radialCut35 r v τ' ≠ radialCut35 r v τ ∧
      ∃ t' ∈ Ioc t 1, (r.path.map (diskToHalf v)).part 0 t' = radialCut35 r v τ' := by
  sorry

/-- OPEN, deterministic radial Loewner. What is removed in a short time is small in the chart.
No `K`: every continuous driver. Away from the driver point the flow has bounded speed and cannot
reach the circle. -/
theorem hullSmall35 (W : Angle) (hW : Continuous W) (τ : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ q q' : ℝ≥0, q ≤ q' → (τ:ℝ)-δ ≤ q → (q':ℝ) ≤ τ+δ →
      ∀ z ∈ radialDomain W q, z ∉ radialDomain W q' →
        ‖radialMap W q z - cis (W q)‖ < ε := by
  sorry

/-- OPEN, deterministic. A cut at which `∞` and `u` are still together is a cut at a finite radial
time, and a half disc at the point `1`, which stands for `∞` in the chart of `u`, has not been removed.
The same for every `K`: `1` is not on the closed initial piece of the trace and is a limit of the domain,
so a whole half disc at `1` is in the component which contains the centre (`diskGenerated`). -/
theorem cutParamPole35 (r : Radial) (hr : r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0))
    (u : ℂ) (hu : u ∈ H) (t : ℝ) (ht : t ∈ unitInterval)
    (hav : availableTogether half pole (pt u) (r.path.map (diskToHalf u)) t) :
    ∃ τ : ℝ≥0, (r.path.map (diskToHalf u)).part 0 t = radialCut35 r u τ ∧
      ∃ η : ℝ, 0 < η ∧ Metric.ball (1:ℂ) η ∩ D ⊆ r.dom τ := by
  sorry

/-- OPEN, deterministic radial Loewner, the boundary form of `clearance35`. A half disc at `1` which is in
the domain at time `τ` has a smaller half disc which stays in it a little longer, uniformly away from the
driver point. No `K`: every continuous driver which does not start at `1` (needed: at `τ = 0` nothing has
been removed, whatever the driver). The boundary points near `1` have not been swallowed by time `τ`. -/
theorem clearancePole35 (W : Angle) (hW : Continuous W) (h1 : cis (W 0) ≠ 1) (τ : ℝ≥0)
    (η : ℝ) (hη : 0 < η) (hdom : Metric.ball (1:ℂ) η ∩ D ⊆ radialDomain W τ) :
    ∃ c > 0, ∃ η' > 0, ∃ δ > 0, ∀ x : ℝ≥0, (x:ℝ) ≤ τ+δ → ∀ z ∈ Metric.ball (1:ℂ) η' ∩ D,
      z ∈ radialDomain W x ∧ c ≤ ‖radialMap W x z - cis (W x)‖ := by
  sorry

/-- OPEN, the hard piece. Fix a radial time `q`, a radius `ρ < 1` and a half disc at `1`. If at time `q`
that half disc is in the domain and outside the cap of radius `ρ` at the tip, then as long as the radial
branch to `u` only removes points of that cap, a chordal branch which has passed through a cut of it at a
time `τ ≥ q` passes through the later cut too.

Test. 4<K<6, 6≤K<8, K≥8: the cap does not contain `0` or the half disc, its complement in the disc is
connected, so `u` and `∞` are not separated up to `q'`, and target invariance (the circular word of
`interiorGraph` has total `K-6`) says the chordal and the radial branch agree; for K≥8 the paths fill the
cap, which changes nothing. Marks inside the cap stay force points of the chordal graph. `q = 0`: the
launch. A pocket closing inside the cap contains neither `u` nor the far end. Neither target is swallowed
or hit while it is outside the cap. -/
theorem chordCapFollow35 (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.legal)
    (hg : FieldGraph K w (graphPath K w)) (u : ℂ) (hu : u ∈ H) (hiu : interiorGraph K w u)
    (q : ℝ≥0) (ρ η : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hη : 0 < η) :
    ∀ᵐ h ∂w.field K, let r := radialTarget K w u h
      (∀ z ∈ Metric.ball (1:ℂ) η ∩ D, z ∈ r.dom q ∧ ρ < ‖r.g q z - cis (r.W q)‖) →
      ∀ τ q' : ℝ≥0, q ≤ τ → τ ≤ q' →
        (∀ z ∈ r.dom q, z ∉ r.dom q' → ‖r.g q z - cis (r.W q)‖ < ρ) →
        ∀ t ∈ unitInterval, (graphPath K w h).part 0 t = radialCut35 r u τ →
          ∃ t' ∈ unitInterval, t ≤ t' ∧
            (graphPath K w h).part 0 t' = radialCut35 r u q' := by
  sorry

theorem ratTime35 (τ : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ q : ℚ≥0, (q:ℝ≥0) ≤ τ ∧ (τ:ℝ)-δ ≤ ((q:ℝ≥0):ℝ) := by
  by_cases h : (τ:ℝ) ≤ δ
  · exact ⟨0, by simp, by simp [h]⟩
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show (τ:ℝ)-δ < τ by linarith)
  have hq : 0 ≤ q := by
    have : (0:ℝ) ≤ (q:ℝ) := by linarith
    exact_mod_cast this
  have e : (((q.toNNRat : ℚ≥0) : ℝ≥0) : ℝ) = (q:ℝ) := by
    have : ((q.toNNRat : ℚ≥0) : ℚ) = q := Rat.coe_toNNRat q hq
    change ((q.toNNRat : ℚ≥0) : ℝ) = (q:ℝ)
    rw [← Rat.cast_nnratCast, this]
  refine ⟨q.toNNRat, ?_, by rw [e]; exact h1.le⟩
  rw [← NNReal.coe_le_coe, e]
  exact h2.le

/-- The words of `roots/35.3/MenuRoot.lean`. -/
theorem chord_disk35 (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.legal)
    (hg : FieldGraph K w (graphPath K w)) (u : ℂ) (hu : u ∈ H) (hi : interiorGraph K w u) :
    ∀ᵐ h ∂w.field K, Advance35 half pole (pt u) (graphPath K w h) (interiorTarget K w u h) := by
  have hcap : ∀ᵐ h ∂w.field K, ∀ (q : ℚ≥0) (ρ η : ℚ), (0:ℝ) < ρ → (ρ:ℝ) < 1 → (0:ℝ) < η →
      let r := radialTarget K w u h
      (∀ z ∈ Metric.ball (1:ℂ) η ∩ D, z ∈ r.dom q ∧ (ρ:ℝ) < ‖r.g q z - cis (r.W q)‖) →
      ∀ τ q' : ℝ≥0, (q:ℝ≥0) ≤ τ → τ ≤ q' →
        (∀ z ∈ r.dom q, z ∉ r.dom q' → ‖r.g q z - cis (r.W q)‖ < ρ) →
        ∀ t ∈ unitInterval, (graphPath K w h).part 0 t = radialCut35 r u τ →
          ∃ t' ∈ unitInterval, t ≤ t' ∧
            (graphPath K w h).part 0 t' = radialCut35 r u q' := by
    refine ae_all_iff.2 fun q => ae_all_iff.2 fun ρ => ae_all_iff.2 fun η => ?_
    by_cases hc : (0:ℝ) < ρ ∧ (ρ:ℝ) < 1 ∧ (0:ℝ) < η
    · filter_upwards [chordCapFollow35 K w hK hw hg u hu hi q ρ η hc.1 hc.2.1 hc.2.2] with h hh
      exact fun _ _ _ => hh
    · exact ae_of_all _ fun h h1 h2 h3 => (hc ⟨h1, h2, h3⟩).elim
  have hstart : ∀ᵐ h ∂w.field K, (graphPath K w h).start = pt 0 := by
    have hp : ∀ᵐ p ∂paired K w, (graphPath K w p.2).start = pt 0 := by
      filter_upwards [hg.2, IGBlueprint.Lib.N37_3.ae_paired_geom (show 0 < K by linarith) hw.1]
        with p h1 h2
      rw [h1]; exact h2.1
    rw [← IGBlueprint.Lib.N37_3.paired_snd (show 0 < K by linarith) hw.1]
    exact (ae_map_iff measurable_snd.aemeasurable
      ((IGBlueprint.Lib.N4_3Start.measurableSet_start (pt 0)).preimage hg.1)).2 hp
  have hseed : cis (w.circular K u).w ≠ 1 := by
    have hu' : 0 < u.im := hu
    have e : (w.circular K u).w = 2*u.arg := by
      change 2*(u-(0:ℝ)).arg = 2*u.arg
      simp
    have h0 : 0 ≤ u.arg := Complex.arg_nonneg_iff.2 hu'.le
    have h1 : u.arg ≠ 0 := fun h => hu'.ne' (Complex.arg_eq_zero_iff.1 h).2
    have h2 : u.arg < π := Complex.arg_lt_pi_iff.2 (Or.inr hu'.ne')
    have h3 : 0 < u.arg := lt_of_le_of_ne h0 h1.symm
    rw [e, cis, Ne, Complex.exp_eq_one_iff]
    rintro ⟨n, hn⟩
    have hr := congrArg Complex.im hn
    simp at hr
    have hn0 : (0:ℝ) < n := by
      by_contra hc
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (show (0:ℝ) ≤ 2*π by positivity)
      linarith
    have hn1 : (n:ℝ) < 1 := by
      by_contra hc
      have := mul_le_mul_of_nonneg_right (not_lt.1 hc) (show (0:ℝ) ≤ 2*π by positivity)
      linarith
    have a : (0:ℤ) < n := by exact_mod_cast hn0
    have b : n < (1:ℤ) := by exact_mod_cast hn1
    omega
  filter_upwards [hcap, hstart, driver35 K w hK u hu hi, hi.2.2.2.2.2] with h hc ha hd hr
  have hb : (interiorTarget K w u h).start = pt 0 := start35 K w u hu _ hr hd.2
  refine ⟨ha.trans hb.symm, fun t ht s hs he hav => ?_⟩
  have hav' : availableTogether half pole (pt u) (interiorTarget K w u h) s := by
    unfold availableTogether at hav ⊢
    rw [← he]
    exact hav
  obtain ⟨τ, hτ, η, hη, hdom⟩ := cutParamPole35 _ hr u hu s hs hav'
  obtain ⟨c, hc0, η', hη', δ₁, hδ₁, H1⟩ :=
    clearancePole35 _ hd.1 (by rw [hd.2]; exact hseed) τ η hη hdom
  have hc' : 0 < min c 1 := lt_min hc0 one_pos
  obtain ⟨δ₂, hδ₂, H2⟩ := hullSmall35 _ hd.1 τ (min c 1/2) (by linarith)
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have m1 := min_le_left δ₁ δ₂
  have m2 := min_le_right δ₁ δ₂
  obtain ⟨q, hqτ, hqδ⟩ := ratTime35 τ _ hδ
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn (show min c 1/2 < min c 1 by linarith)
  obtain ⟨η₀, hη₀, hη₁⟩ := exists_rat_btwn hη'
  set q' : ℝ≥0 := τ + (min δ₁ δ₂).toNNReal with hq'
  have hττ : τ < q' := lt_add_of_pos_right τ (Real.toNNReal_pos.2 hδ)
  have hq'v : (q':ℝ) = τ + min δ₁ δ₂ := by
    rw [hq', NNReal.coe_add, Real.coe_toNNReal _ hδ.le]
  have hqτ' : (((q:ℝ≥0)):ℝ) ≤ τ := NNReal.coe_le_coe.2 hqτ
  have hcl : ∀ z ∈ Metric.ball (1:ℂ) η₀ ∩ D, z ∈ (radialTarget K w u h).dom q ∧
      (ρ:ℝ) < ‖(radialTarget K w u h).g q z - cis ((radialTarget K w u h).W q)‖ := by
    intro z hz
    have H := H1 q (by linarith) z ⟨Metric.ball_subset_ball hη₁.le hz.1, hz.2⟩
    exact ⟨H.1, hρ2.trans_le ((min_le_left c 1).trans H.2)⟩
  have hsmall := fun z hz hz' => (H2 q q' (hqτ.trans hττ.le) (by linarith) (by linarith) z hz hz').trans
    hρ1
  obtain ⟨hnecut, s', hs', hbq⟩ := cutExtend35 _ hr u hu τ q' hττ s hs hτ
  obtain ⟨t', ht', htt, haq⟩ := hc q ρ η₀ (by linarith) (hρ2.trans_le (min_le_right c 1)) hη₀
    hcl τ q' hqτ hττ.le hsmall t ht (he.trans hτ)
  refine ⟨t', ⟨lt_of_le_of_ne htt ?_, ht'.2⟩, s', hs', haq.trans hbq.symm⟩
  intro hsame
  subst hsame
  exact hnecut (haq.symm.trans (he.trans hτ))

/-- The words are those of the hypothesis of `menu35_of_disks`. -/
theorem chordDisk35_of : ChordDisk35 := chord_disk35

end IGBlueprint.Lib.N35_3

#leftovers IGBlueprint.Lib.N35_3.chordDisk35_of
