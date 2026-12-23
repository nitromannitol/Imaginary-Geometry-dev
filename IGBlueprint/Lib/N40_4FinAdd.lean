import IGBlueprint.Lib.N40_4FinLsw

/-!
# Node 40.4: the field in the disk at a fixed time after the last change

`disk_at`: at a fixed rational time `q` after all changes of the plan, the field seen in the chart of the held ray at `q` is
described by countably many pairs of a state and a field in the disk, and given the state the field has the law of the word
of the held ray at `q`. The time is added to the plan as a change without a change of the angle.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N40_2Rep
open IGBlueprint.Lib.N40_3Fin (turnSum Lst)
open IGBlueprint.Lib.N29_1 (cutExteriorField)
open IGBlueprint.Lib.N21_2Fin (radC radC_of_mem)

variable {p : Seed} {K θ : ℝ} {F : CircleWord → DiskField → Radial} {S : List (ℝ × ℤ)} {j : ℕ}

/-- The stop at the time `q` after all changes. -/
def ratStop (q : ℚ) : PlaneStop := fun r _ => if ∀ i ∈ r, i.2 < (q : ℝ) then some (q : ℝ) else none

theorem ratStop_valid (q : ℚ) : (ratStop q).valid := rational_valid (fun _ => q) 0 0

/-- The change at the time `q` to the angle `θ`. -/
def ratChg (q : ℚ) (h : θ ∈ strictAngles) : Chg := ⟨(ratStop q, θ), ratStop_valid q, h⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The state at the time `q`.** -/
theorem one_stop [IsFiniteMeasure P] (hF : Choice p F) (hp : p.sector K) (hs : N40_2Rep.Stage p S j θ)
    {X : Ω → St × DiskField} {E : Set Ω} (hE : MeasurableSet E) (hX : Lw p S j (P.restrict E) X) (q : ℚ) :
    ∃ (X' : ℕ → Ω → St × DiskField) (E' : ℕ → Set Ω), (∀ m, MeasurableSet (E' m) ∧ E' m ⊆ E ∧
        Lw p (turnS S (dlt p θ θ)) (j + 1) (P.restrict (E' m)) (X' m)) ∧
      ∀ᵐ ω ∂P, ω ∈ E → ∀ g c, Inv F p g S j θ c (X ω) →
        ((∀ i ∈ c.stages, i.2 < (q : ℝ)) → (X ω).1.2.2.1 < q → ∃ m, ω ∈ E' m) ∧
        ∀ m, ω ∈ E' m → (∀ i ∈ c.stages, i.2 < (q : ℝ)) ∧ (X' m ω).1.2.2.2.2 = (c.marks q).turn 0 ∧
          (c.marks q).total = p.ρ ∧
          cutExteriorField p c.e q (shift g (θ * p.σ)) = restrictField punctured (X' m ω).2 := by
  have hq : 0 < p.q := hp.2.2.1.1
  let i : Chg := ratChg q hs.ang
  have hr := reads _ i.2.1
  let X' : ℕ → Ω → St × DiskField := fun m ω => nxP F p S j θ i (m + 1) (X ω)
  let E' : ℕ → Set Ω := fun m => {ω | ((X ω).1.2.2.1, (X' m ω).1.2.2.1) ∈ gapC m} ∩ E
  have hX' (m : ℕ) : Lw p (turnS S (dlt p θ i.1.2)) (j + 1) (P.restrict (E' m)) (X' m) := by
    have h1 := hX.step i.2.1 hr hF hp hs i.1.2 (m + 1) (measurableSet_gapC m)
    rwa [Measure.restrict_restrict] at h1
    exact (hX.meas.fst.snd.snd.fst.prodMk ((measurable_nxS hF hr (m+1) θ i.1.2).comp hX.meas).snd.snd.fst)
      (measurableSet_gapC m)
  have mE' (m : ℕ) : MeasurableSet (E' m) :=
    ((hX.meas.fst.snd.snd.fst.prodMk (hX' m).meas.fst.snd.snd.fst) (measurableSet_gapC m)).inter hE
  refine ⟨X', E', fun m => ⟨mE' m, inter_subset_right, hX' m⟩, ?_⟩
  have hbad : ∀ᵐ ω ∂P, ∀ m, ω ∈ E' m → X' m ω ∉ badF F (turnS S (dlt p θ i.1.2)) (j + 1) ∪ fillN p :=
    ae_all_iff.2 fun m => (ae_restrict_iff' (mE' m)).1 ((hX' m).null hq (nul_ok hp hF _ _ _ (hs.next i.2.2)))
  filter_upwards [hbad] with ω b1 hω g c h
  have hpth : pth F (X ω) = rd F (X ω) := radC_of_mem h.ok.frm.reg.cont
  have htm : ∀ m, (X' m ω).1.2.2.1 = (X ω).1.2.2.1 +
      (stopT (rdH i.1.1 i.2.1) (rdE i.1.1 i.2.1) j (m+1) (X ω).1 (rd F (X ω)) : ℝ) := fun m => by
    show (X ω).1.2.2.1 + ((stopT _ _ j (m+1) (X ω).1 (pth F (X ω)) : ℝ≥0) : ℝ) = _
    rw [hpth]
  have hrat {t : ℝ} : i.1.1 c.stages c.e = some t ↔ (∀ i ∈ c.stages, i.2 < (q : ℝ)) ∧ t = q := by
    show (if _ then _ else _) = _ ↔ _
    split_ifs with h1
    · rw [Option.some_inj]; exact ⟨fun h => ⟨h1, h.symm⟩, fun h => h.2.symm⟩
    · exact ⟨fun h => absurd h (by simp), fun h => absurd h.1 h1⟩
  constructor
  · intro h0 h1
    have e := hrat.2 ⟨h0, rfl⟩
    set m := ⌊(q : ℝ) - (X ω).1.2.2.1⌋₊ with hm
    have h2 : (m : ℝ) ≤ q - (X ω).1.2.2.1 := Nat.floor_le (by linarith)
    have h3 : q - (X ω).1.2.2.1 < m + 1 := Nat.lt_floor_add_one _
    have h4 : (q : ℝ) ≤ (X ω).1.2.2.1 + (m + 1 : ℕ) := by push_cast; linarith
    have h5 := stopT_eq hr h.held hs.shp.lt h.ok.frm (n := m + 1) (t := q) (by rw [h.ext, ← h.stages]; exact e) h1 h4
    refine ⟨m, ?_, hω⟩
    show ((X ω).1.2.2.1, (X' m ω).1.2.2.1) ∈ gapC m
    rw [htm m, h5]; exact ⟨h2, h3⟩
  · intro m hmE
    have h1 : ((X ω).1.2.2.1, (X' m ω).1.2.2.1) ∈ gapC m := hmE.1
    rw [htm m] at h1
    have h2 : stopT (rdH i.1.1 i.2.1) (rdE i.1.1 i.2.1) j (m+1) (X ω).1 (rd F (X ω)) < (m + 1 : ℕ) := by
      have h3 := h1.2
      rw [add_sub_cancel_left] at h3
      exact_mod_cast h3
    obtain ⟨t, c1, c2, c3, -⟩ := stop_of_lt hr h.held hs.shp.lt h.ok.frm h2
    rw [h.ext, ← h.stages] at c1
    obtain ⟨v, hv, e1, -, h3⟩ := h.change (B := fun S j => badF F S j ∪ fillN p) hs i c1 c2 c3 (fun _ _ => subset_rfl) (b1 m hmE)
    obtain ⟨c4, rfl⟩ := hrat.1 c1
    have hsv : (X' m ω).1.2.2.1 = q := by
      show (nxP F p S j θ i (m+1) (X ω)).1.2.2.1 = q
      rw [e1]; exact hv
    refine ⟨c4, ?_, (h.marks_ok hs hp c2.le).2, ?_⟩
    · show (nxP F p S j θ i (m+1) (X ω)).1.2.2.2.2 = _
      rw [e1, ← hv, h.marks v, atCut_eq_wd h.held.shp]
      show (wd S _ _).turn (dlt p θ θ) = _
      congr 1
      unfold dlt; simp
    · have h5 := h3.fld
      have h6 : N22_1Fin.SamePast (changeF F c p g q θ).e c.e q := by
        have := N40_3Fin.Held.same (h.held_next hs e1) h3.held
        rwa [show (nxP F p S j θ i (m+1) (X ω)).1.2.2.1 = q from hsv] at this
      rw [show (nxP F p S j θ i (m+1) (X ω)).1.2.2.1 = q from hsv] at h5
      rw [← cut_congr h6]; exact h5

theorem shs {U : Window} (g : Fld U) (a b : ℝ) : shift (shift g a) b = shift g (a + b) := by
  ext φ
  rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply, N25_2Pin.shift_apply]
  ring

/-- The held ray of the grounded field, read from the held ray of another lift. -/
theorem lift_change {c : HeldRay} {h : PlaneField} (hq : 0 < p.q) (N m : ℤ) (q : ℝ) (hg : c.e.generated)
    (ht : (c.marks q).total = p.ρ) (θ : ℝ) :
    cutExteriorField p (turned N c).e q (shift (shift h (N * p.r)) (θ * p.σ)) =
        shift (cutExteriorField p (turned m c).e q (shift (shift h (m * p.r)) (θ * p.σ))) ((N - m : ℤ) * p.r) ∧
      ∀ z, ((turned N c).marks q).harmonic p.q p.C z = ((turned m c).marks q).harmonic p.q p.C z + (N - m : ℤ) * p.r := by
  have hper : ((c.marks q).total + 2) * π / Real.sqrt p.q = p.r := by
    unfold Seed.r lam InteractingSLE.sleLambda; rw [ht]; ring
  have e1 (n : ℤ) (H : PlaneField) : cutExteriorField p (turned n c).e q H = cutExteriorField p c.e q H := rfl
  constructor
  · rw [e1, e1, ← cut_shift hg]
    congr 1
    simp only [shs]
    congr 1; push_cast; ring
  · intro z
    have e2 (n : ℤ) : ((turned n c).marks q).harmonic p.q p.C z = (c.marks q).harmonic p.q p.C z + n * p.r := by
      show (tw (-(2 * π * n)) (c.marks q)).harmonic p.q p.C z = _
      rw [show -(2 * π * (n : ℝ)) = 2 * π * ((-n : ℤ) : ℝ) by push_cast; ring, harmonic_tw _ hq, hper]
      push_cast; ring
    rw [e2, e2]; push_cast; ring

/-- A state at the time `q`, with the law of its field. -/
structure At (p : Seed) (P : Measure Ω) where
  S : List (ℝ × ℤ)
  j : ℕ
  Y : Ω → St × DiskField
  E : Set Ω
  mE : MeasurableSet E
  law : Lw p S j (P.restrict E) Y

/-- **The disk field at a rational time after all changes.** -/
theorem disk_at (hp : p.sector K) {u : StrictPlan} (hu : u.valid) (q : ℚ) :
    ∃ (κ : Type) (_ : Countable κ) (W : κ → At p (wpField p.r)), ∀ᵐ x ∂wpField p.r,
      let c := run u p (sectorField p x)
      (c.done = false → (∀ i ∈ c.stages, i.2 < (q : ℝ)) → ∃ k, x ∈ (W k).E) ∧
      ∀ k, x ∈ (W k).E → c.done = false ∧ (∀ i ∈ c.stages, i.2 < (q : ℝ)) ∧ ∃ a : ℝ,
        restrictField punctured ((W k).Y x).2 = shift (cutExteriorField p c.e q (shift (sectorField p x) (c.angle * p.σ))) a ∧
        ∀ z, ((W k).Y x).1.2.2.2.2.harmonic p.q p.C z = (c.marks q).harmonic p.q p.C z + a := by
  have hq : 0 < p.q := hp.2.2.1.1
  have hF : Choice p fun a h => jointDisk p.q p.b ((p.C,a),h) := choice_jointDisk hp.2.2.1.1
  have hprob : IsProbabilityMeasure (wpField p.r) := (N22_1Fin.isWPField_wpField (N21_3Fin.r_pos hp.2.2.1)).1
  -- a state before `q`
  obtain ⟨κ, hκ, W, hW⟩ : ∃ (κ : Type) (_ : Countable κ) (W : κ → Endl p (wpField p.r)), ∀ᵐ x ∂wpField p.r,
      ((run u p x.rep).done = false → (∀ i ∈ (run u p x.rep).stages, i.2 < (q : ℝ)) → ∃ k, x ∈ (W k).E ∧ ((W k).X x).1.2.2.1 < q) ∧
      ∀ k, x ∈ (W k).E → (run u p x.rep).done = false ∧ ∃ N : ℤ,
        Inv (fun a h => jointDisk p.q p.b ((p.C,a),h)) p (shift x.rep (N * p.r)) (W k).S (W k).j (W k).θ
          (run u p (shift x.rep (N * p.r))) ((W k).X x) := by
    rcases hc : u.changes with _ | ⟨i, L⟩
    · obtain ⟨n, hn⟩ := exists_nat_gt (-(q : ℝ))
      obtain ⟨X, hX, hXe⟩ := start_law hp hu.1 hF n
      have hrun : ∀ g, run u p g = HeldRay.start p g u.first := fun g => by unfold run; rw [hc]; rfl
      refine ⟨Unit, inferInstance, fun _ => ⟨_, _, u.first, X, univ, stage_one hu.1, by simp [turnSum], .univ,
        by rw [Measure.restrict_univ]; exact hX⟩, ?_⟩
      filter_upwards [hXe] with x ⟨N, h1, _, h2⟩
      refine ⟨fun _ _ => ⟨(), mem_univ _, by show (X x).1.2.2.1 < q; rw [h2]; linarith⟩, fun _ _ => ⟨by rw [hrun]; rfl, N, ?_⟩⟩
      rw [hrun]; exact h1
    · obtain ⟨κ, hκ, W, hW⟩ := run_law hp hu
      refine ⟨κ, hκ, W, ?_⟩
      filter_upwards [hW, shiftStep K p u hp hu] with x ⟨h1, h2⟩ h3
      refine ⟨fun h4 h5 => ?_, fun k hk => ⟨(h2 k hk).1, ?_⟩⟩
      · obtain ⟨k, hk⟩ := h1 h4
        obtain ⟨-, N, h6, h7⟩ := h2 k hk
        refine ⟨k, hk, ?_⟩
        have h8 := h6.stages
        rw [h3 N] at h8
        have h9 : (run u p x.rep).stages ≠ [] := 
          N40_3Fin.stages_ne (F := fun a h => jointDisk p.q p.b ((p.C,a),h)) (θ₀ := u.first) (v := u.changes) (by rw [hc]; simp) h4
        obtain ⟨i, hi, he⟩ := h7 (by rw [← h8]; exact h9)
        rw [← he]; exact h5 i (by rw [← h8] at hi; exact hi)
      · obtain ⟨-, N, h6, -⟩ := h2 k hk
        exact ⟨N, h6⟩
  choose X' E' h1 h2 using fun k => one_stop hF hp (W k).stage (W k).mE (W k).law q
  refine ⟨κ × ℕ, inferInstance, fun k => ⟨_, _, X' k.1 k.2, E' k.1 k.2, (h1 k.1 k.2).1, (h1 k.1 k.2).2.2⟩, ?_⟩
  filter_upwards [hW, ae_all_iff.2 h2, shiftStep K p u hp hu] with x ⟨a1, a2⟩ a3 a4
  set c₀ := run u p x.rep
  set m := (lowerWall p x.rep).sequence.groundIndex
  have hc : run u p (sectorField p x) = turned m c₀ := a4 m
  show ((run u p (sectorField p x)).done = false → _ → _) ∧ _
  rw [hc]
  constructor
  · intro h3 h4
    obtain ⟨k, hk, ht⟩ := a1 h3 h4
    obtain ⟨-, N, h5⟩ := a2 k hk
    obtain ⟨n, hn⟩ := (a3 k hk _ _ h5).1 (by rw [a4 N]; exact h4) ht
    exact ⟨(k, n), hn⟩
  · rintro ⟨k, n⟩ hn
    have hk := (h1 k n).2.1 hn
    obtain ⟨h3, N, h5⟩ := a2 k hk
    obtain ⟨h6, h7, h8, h9⟩ := (a3 k hk _ _ h5).2 n hn
    have hg := h5.held.gen
    have hθ := h5.angle
    rw [a4 N] at h6 h7 h8 h9 hg hθ
    have hg0 : c₀.e.generated := by
      have := gen_addIndex hg (-N)
      have e : (c₀.e.addIndex N).addIndex (-N) = c₀.e := by
        unfold PlaneRay.addIndex
        show PlaneRay.mk _ _ _ = _
        congr 1; funext s; push_cast; ring
      rwa [show (turned N c₀).e.addIndex (-N) = c₀.e from e] at this
    have h10 : (c₀.marks q).total = p.ρ := by
      have : (tw (-(2 * π * N)) (c₀.marks q)).total = p.ρ := h8
      rw [← this]; exact total_tw.symm
    obtain ⟨b1, b2⟩ := lift_change (h := x.rep) hq N m q hg0 h10 (turned m c₀).angle
    refine ⟨h3, h6, (N - m : ℤ) * p.r, ?_, fun z => ?_⟩
    · rw [show sectorField p x = shift x.rep (m * p.r) from rfl, ← b1]
      have : (turned m c₀).angle = (W k).θ := hθ
      rw [this]; exact h9.symm
    · show (X' k n x).1.2.2.2.2.harmonic p.q p.C z = _
      rw [h7, harmonic_turnW, ← b2 z]; ring

end IGBlueprint.Lib.N40_4Fin
