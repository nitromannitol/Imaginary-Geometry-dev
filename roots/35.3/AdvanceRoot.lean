/-
Root file of a node that is not finished; not part of the library. It derives its last theorem from the
pieces stated here; the pieces carry `sorry`. HANDOVER-35.3-42.2.md says which of them are proved, and in
which module.
-/
import Lean
import IGBlueprint.Lib.N35_3MenuTurn

/-! Node 35.3, `disk_disk35` of `MenuRoot.lean`: the cut into pieces. Only the pieces
are stated; none is proved.

The derivation: at a common cut where `v` and `u` are still together, the branch to `v` is at some
radial time `τ`. Take a rational radial time `q ≤ τ` and a rational radius `ρ` so small that the other
target stays outside the cap of radius `ρ` at the tip in the chart at time `q`, and so near `τ` that
everything removed between `q` and a time `q' > τ` lies in that cap. There the other branch follows
(`capFollow35`, the only piece about probability besides `driver35`). `max35` and `splitAt35`, already
proved, then give agreement up to the separation.

`n33_1` is not used. Inside a proof of `capFollow35` the plan is: domain Markov at the radial time
(`n21_1`) for both branches, then both follow one chordal graph in the cap (`n24_1`, interior charge
zero), with the pole moved by `disk_turn35` (proved). -/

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

/-- OPEN, deterministic. A cut at which the two targets are still together is a cut at a finite radial
time, and the other target has not been removed at that time.
The same for every `K`: at the end of the path `v` lies on the trace, and the domain of radial time `τ`
is the component of the complement which contains the centre (`diskGenerated`). -/
theorem cutParam35 (r : Radial) (hr : r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0))
    (v u : ℂ) (hv : v ∈ H) (hu : u ∈ H) (hne : u ≠ v) (t : ℝ) (ht : t ∈ unitInterval)
    (hav : availableTogether half (pt v) (pt u) (r.path.map (diskToHalf v)) t) :
    ∃ τ : ℝ≥0, (r.path.map (diskToHalf v)).part 0 t = radialCut35 r v τ ∧
      (u-v)/(u-star v) ∈ r.dom τ := by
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

/-- OPEN, deterministic radial Loewner. A point which is in the domain at time `τ` stays in it a little
longer, and uniformly away from the driver point. No `K`: every continuous driver. -/
theorem clearance35 (W : Angle) (hW : Continuous W) (τ : ℝ≥0) (ζ : ℂ)
    (hζ : ζ ∈ radialDomain W τ) :
    ∃ c > 0, ∃ δ > 0, ∀ x : ℝ≥0, (x:ℝ) ≤ τ+δ →
      ζ ∈ radialDomain W x ∧ c ≤ ‖radialMap W x ζ - cis (W x)‖ := by
  sorry

/-- OPEN, the hard piece. Fix a radial time `q` and a radius `ρ < 1`. If at time `q` the other target
is outside the cap of radius `ρ` at the tip, then as long as the branch to `v` only removes points of
that cap, a branch to `u` which has passed through a cut of it at a time `τ ≥ q` passes through the
later cut too.

Test. 4<K<6, 6≤K<8, K≥8: the cap does not contain `0` or the other target, its complement in the disc
is connected, so the two targets are not separated up to `q'`, and target invariance says the branches
agree; for K≥8 the paths fill the cap, which changes nothing. Marks inside the cap stay force points of
the chordal graph. `q = 0`: the launch. A pocket closing inside the cap does not contain the other
target. The target is neither swallowed nor hit while it is outside the cap. -/
theorem capFollow35 (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.branching K)
    (v u : ℂ) (hv : v ∈ H) (hu : u ∈ H) (hne : u ≠ v)
    (hiv : interiorGraph K w v) (hiu : interiorGraph K w u)
    (q : ℝ≥0) (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ∀ᵐ h ∂w.field K, let r := radialTarget K w v h
      (u-v)/(u-star v) ∈ r.dom q → ρ < ‖r.g q ((u-v)/(u-star v)) - cis (r.W q)‖ →
      ∀ τ q' : ℝ≥0, q ≤ τ → τ ≤ q' →
        (∀ z ∈ r.dom q, z ∉ r.dom q' → ‖r.g q z - cis (r.W q)‖ < ρ) →
        ∀ s ∈ unitInterval, (interiorTarget K w u h).part 0 s = radialCut35 r v τ →
          ∃ s' ∈ unitInterval, s ≤ s' ∧
            (interiorTarget K w u h).part 0 s' = radialCut35 r v q' := by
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
theorem disk_disk35 (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.branching K)
    (v u : ℂ) (hv : v ∈ H) (hu : u ∈ H) (hne : u ≠ v)
    (hiv : interiorGraph K w v) (hiu : interiorGraph K w u) :
    ∀ᵐ h ∂w.field K, Advance35 half (pt v) (pt u)
      (interiorTarget K w v h) (interiorTarget K w u h) := by
  have hcap : ∀ᵐ h ∂w.field K, ∀ (q : ℚ≥0) (ρ : ℚ), (0:ℝ) < ρ → (ρ:ℝ) < 1 →
      let r := radialTarget K w v h
      (u-v)/(u-star v) ∈ r.dom q → (ρ:ℝ) < ‖r.g q ((u-v)/(u-star v)) - cis (r.W q)‖ →
      ∀ τ q' : ℝ≥0, (q:ℝ≥0) ≤ τ → τ ≤ q' →
        (∀ z ∈ r.dom q, z ∉ r.dom q' → ‖r.g q z - cis (r.W q)‖ < ρ) →
        ∀ s ∈ unitInterval, (interiorTarget K w u h).part 0 s = radialCut35 r v τ →
          ∃ s' ∈ unitInterval, s ≤ s' ∧
            (interiorTarget K w u h).part 0 s' = radialCut35 r v q' := by
    refine ae_all_iff.2 fun q => ae_all_iff.2 fun ρ => ?_
    by_cases hρ : (0:ℝ) < ρ ∧ (ρ:ℝ) < 1
    · filter_upwards [capFollow35 K w hK hw v u hv hu hne hiv hiu q ρ hρ.1 hρ.2] with h hh
      exact fun _ _ => hh
    · exact ae_of_all _ fun h h1 h2 => (hρ ⟨h1, h2⟩).elim
  filter_upwards [hcap, driver35 K w hK v hv hiv, driver35 K w hK u hu hiu,
    hiv.2.2.2.2.2, hiu.2.2.2.2.2] with h hc hdv hdu hrv hru
  have ha : (interiorTarget K w v h).start = pt 0 := start35 K w v hv _ hrv hdv.2
  have hb : (interiorTarget K w u h).start = pt 0 := start35 K w u hu _ hru hdu.2
  refine ⟨ha.trans hb.symm, fun t ht s hs he hav => ?_⟩
  obtain ⟨τ, hτ, hζ⟩ := cutParam35 _ hrv v u hv hu hne t ht hav
  obtain ⟨c, hc0, δ₁, hδ₁, H1⟩ := clearance35 _ hdv.1 τ _ hζ
  have hc' : 0 < min c 1 := lt_min hc0 one_pos
  obtain ⟨δ₂, hδ₂, H2⟩ := hullSmall35 _ hdv.1 τ (min c 1/2) (by linarith)
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have m1 := min_le_left δ₁ δ₂
  have m2 := min_le_right δ₁ δ₂
  obtain ⟨q, hqτ, hqδ⟩ := ratTime35 τ _ hδ
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn (show min c 1/2 < min c 1 by linarith)
  set q' : ℝ≥0 := τ + (min δ₁ δ₂).toNNReal with hq'
  have hττ : τ < q' := lt_add_of_pos_right τ (Real.toNNReal_pos.2 hδ)
  have hq'v : (q':ℝ) = τ + min δ₁ δ₂ := by
    rw [hq', NNReal.coe_add, Real.coe_toNNReal _ hδ.le]
  have hqτ' : (((q:ℝ≥0)):ℝ) ≤ τ := NNReal.coe_le_coe.2 hqτ
  have H1q := H1 q (by linarith)
  have hcl : (ρ:ℝ) < ‖radialMap (radialTarget K w v h).W q ((u-v)/(u-star v))
      - cis ((radialTarget K w v h).W q)‖ :=
    hρ2.trans_le ((min_le_left c 1).trans H1q.2)
  have hsmall := fun z hz hz' => (H2 q q' (hqτ.trans hττ.le) (by linarith) (by linarith) z hz hz').trans
    hρ1
  obtain ⟨s', hs', hss, hbq⟩ := hc q ρ (by linarith) (hρ2.trans_le (min_le_right c 1))
    H1q.1 hcl τ q' hqτ hττ.le hsmall s hs (he.symm.trans hτ)
  obtain ⟨hnecut, t', ht', haq⟩ := cutExtend35 _ hrv v hv τ q' hττ t ht hτ
  refine ⟨t', ht', s', ⟨lt_of_le_of_ne hss ?_, hs'.2⟩, haq.trans hbq.symm⟩
  intro hsame
  subst hsame
  exact hnecut (hbq.symm.trans (he.symm.trans hτ))

/-- The words are those of the hypothesis of `menu35_of_disks`. -/
theorem diskDisk35_of : DiskDisk35 := disk_disk35

end IGBlueprint.Lib.N35_3

#leftovers IGBlueprint.Lib.N35_3.diskDisk35_of
