import IGBlueprint.Lib.N57_2FinStm

/-!
# Node 57.2, `RayStep`: the first part of a bank (deterministic, end)

`cut_beyond`: each point of a bank before its end is before a cut of an early time. `stem_of`: if the images of the first parts of the later outward
banks are starts of a curve `R` which stays in the half-plane before its end, then the first part of the outward bank is `R`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N49_2Fin (RR JR cr tl ul)
open IGBlueprint.Lib.N62_7Fin (Clocked exists_clocked)
open IGBlueprint.Lib.N63_7Fin (Fo first_or hit out_cont)

local notation "I" => unitInterval
local notation "fr" => (frontier half : Set Sph)

variable {K : ℝ} {s : Side} {v : ℂ} {g : HField}

/-- **A point before the end of a bank is before the cut of an early time.** -/
theorem cut_beyond (h : Pth K s v g) (hv : v ∈ H) (e : Side) {x : ℝ} (hx : x ∈ I) (hx1 : x < 1) : ∃ n t κ κ', Cl K s v n g t κ κ' ∧
    (geometricBanks K (s.rootWord K) v g e).run x ∉ (liftC (RR K s v g)).run '' Icc 0 (κ (tl K s v n g + t)) := by
  set X := liftC (RR K s v g) with hX
  set w := (geometricBanks K (s.rootWord K) v g e).run x with hw
  obtain ⟨-, l2, -, l4, -⟩ := lift_ok h.fine.whole' h.gen v h.fine.start
  have hP := pre_of_ordered h.isb.ord
  have hne : X.run 0 ≠ w := fun e1 => by
    have h1 : (geometricBanks K (s.rootWord K) v g e).run 1 = X.run 0 := (hP.walk e).2.2
    have h2 := (hP.walk e).1 hx ⟨zero_le_one, le_rfl⟩ (e1.symm.trans h1.symm)
    exact hx1.ne h2
  obtain ⟨δ, hδ, hd⟩ := Metric.isOpen_iff.1 ((isOpen_ne (x := w)).preimage (N17_2Window.continuous_run X)) 0 hne
  obtain ⟨n, t, κ, κ', c, hc⟩ := (cl_ev h hδ).exists
  refine ⟨n, t, κ, κ', c, ?_⟩
  rintro ⟨y, hy, e1⟩
  exact hd (show y ∈ ball (0:ℝ) δ by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hy.1]; exact hy.2.trans_lt hc) e1

section
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- The times up to which a curve is a start of another one. -/
theorem prefix_times (A R : Curve) : IsClosed {y : unitInterval | (A.part 0 y).Prefix R} := by
  have h1 := (prefix_closed R).preimage (N64_3Fin.part_time A)
  have e : {y : unitInterval | (A.part 0 y).Prefix R} = (fun s : unitInterval => Curve.ofRaw (CurveMeas.partOf A.rep 0 s)) ⁻¹' {c | c.Prefix R} := by
    ext y
    show (A.part 0 y).Prefix R ↔ (Curve.ofRaw (CurveMeas.partOf A.rep 0 y)).Prefix R
    rw [CurveMeas.part_eq_partOf]
  rw [e]; exact h1

end

theorem prefix_end {A R : Curve} {p : ℝ} (hp : p ∈ Ioc (0:ℝ) 1) (h : ∀ y ∈ Ico 0 p, (A.part 0 y).Prefix R) : (A.part 0 p).Prefix R := by
  let P : unitInterval := ⟨p, hp.1.le, hp.2⟩
  have h0 : (⟨0, le_rfl, zero_le_one⟩ : unitInterval) < P := hp.1
  have h2 : (Iio P).Nonempty := ⟨_, h0⟩
  have h1 : P ∈ closure (Iio P) := by
    rw [closure_Iio' h2]; exact le_refl P
  exact (prefix_times A R).closure_subset_iff.2 (fun y hy => h y ⟨y.2.1, hy⟩) h1

/-- **The first part of the outward bank.** -/
theorem stem_of (h : Pth K s v g) (hv : v ∈ H) (e : Side) {R : Curve} (hRo : R.openTrace ⊆ half) (hRs : R.start ∈ half)
    (hR : ∀ n, g ∈ Sn K s v n →
      ((((Zb K s n (gN K s v n g) e).map (coverOut (ul s n))).through fr).map (Fo (cr K s v g (tl K s v n g)))).Prefix R) :
    ((geometricBanks K (s.rootWord K) v g e).map (coverOut v)).through fr = R := by
  have hP := pre_of_ordered h.isb.ord
  obtain ⟨-, l2, -, l4, -⟩ := lift_ok h.fine.whole' h.gen v h.fine.start
  have oZ : ContinuousOn (coverOut v) (geometricBanks K (s.rootWord K) v g e).trace := out_cont hv h.occ.2.1 e
  set Z := geometricBanks K (s.rootWord K) v g with hZ
  have hF : ContinuousOn (fun u => coverOut v ((Z e).run u)) I := oZ.comp (N17_2Window.continuous_run _).continuousOn fun u hu => run_mem _ hu
  obtain ⟨φ, hφ⟩ := exists_clocked hF
  set A := (Z e).map (coverOut v) with hA
  have rA : ∀ u ∈ I, A.run (φ u) = coverOut v ((Z e).run u) := hφ.run
  have hr1 : (Z e).run 1 = pole := (hP.walk e).2.2.trans l4
  have hr0 : (Z e).run 0 = pt 0 := (hP.walk e).2.1.trans l2
  have a1 : A.run 1 ∈ fr := by
    have h1 := rA 1 ⟨zero_le_one, le_rfl⟩
    rw [hφ.toClk.one, hr1] at h1
    rw [h1, ← wp_zero]
    have := out_front hv (w := 0)
    rwa [Complex.ofReal_zero] at this
  have a0 : A.run 0 ∉ fr := fun h2 => by
    have h1 := rA 0 ⟨le_rfl, zero_le_one⟩
    rw [hφ.toClk.zero, hr0] at h1
    exact (fr_iff.1 h2).2 (h1 ▸ out_zero_half hv)
  obtain ⟨-, hpf⟩ := hit (c := A) isClosed_frontier (t := 1) ⟨zero_le_one, le_rfl⟩ a1
  have hpI : A.firstTime fr ∈ I := N4_1.firstTime_mem _ _
  set p := A.firstTime fr with hp
  have hp0 : 0 < p := hpI.1.lt_of_ne fun h1 => a0 (by rw [h1]; exact hpf)
  have hpre : (A.part 0 p).Prefix R := by
    refine prefix_end ⟨hp0, hpI.2⟩ fun y hy => ?_
    obtain ⟨x, hx, e1⟩ := hφ.surj (show y ∈ Icc (0:ℝ) 1 from ⟨hy.1, hy.2.le.trans hpI.2⟩)
    have hx1 : x < 1 := hx.2.lt_of_ne fun h1 => by
      rw [h1, hφ.toClk.one] at e1
      exact absurd hpI.2 (not_le.2 (e1 ▸ hy.2))
    obtain ⟨n, t, κ, κ', c, hc⟩ := cut_beyond h hv e hx hx1
    obtain ⟨b, hb, h1, h2⟩ := start_step h hv c e (hR n c.mem) hφ
    have hxb : x ≤ b := not_lt.1 fun h3 => hc (h2 x hx h3)
    have hle : y ≤ min (φ b) p := le_min (e1 ▸ hφ.mono hx hb hxb) hy.2.le
    exact StrongMarkov.prefix_trans (StrongMarkov.prefix_part ⟨hy.1, hy.2.le.trans hpI.2⟩
      ⟨le_min (hφ.maps hb).1 hpI.1, (min_le_right _ _).trans hpI.2⟩ hle) h1
  obtain ⟨r, hr, e1⟩ := hpre
  show A.part 0 p = R
  have e2 : R.run r = A.run p := by
    have := congrArg Curve.finish e1
    rwa [N1_1J.part_finish, N1_1J.part_finish] at this
  have e3 : R.run r ∉ half := by rw [e2]; exact (fr_iff.1 hpf).2
  have hr0 : 0 < r := hr.1.lt_of_ne fun h1 => e3 (by rw [← h1]; exact hRs)
  have hr1 : r = 1 := by
    by_contra h1
    exact e3 (hRo ⟨r, ⟨hr0, hr.2.lt_of_ne h1⟩, rfl⟩)
  rw [← e1, hr1]; exact StrongMarkov.part_zero_one' R

end IGBlueprint.Lib.N57_2Fin
