import IGBlueprint.Lib.N72_6FinGraA
import IGBlueprint.Lib.N66_3FinInc

/-!
# Node 72.6, `GraphStep`: a traversal of a radial path in the clock of its capacity

The same as `N66_2FinDefs`, `N66_2FinGrw` and `N66_3FinTcd`, for `Trg`. `Trw`: the traversal, `Trw.tcl`: its half path traverses the lift.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_6Fin.Gra
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N64_8Fin (tm_mem tm_surj tm_zero tm_strict arc_eq arc_inj kap_nonneg ki)
open IGBlueprint.Lib.N66_2Fin (rho cap_rho rho_cap rho_strict rho_cont rho_zero f_pt pole_not)
open IGBlueprint.Lib.N57_2Fin (Kap liftC wp lc exists_kap)
open IGBlueprint.Lib.N66_3Fin (Gvl lr Tcl valid_clock)
open IGBlueprint.Lib.N29_8Fin (Fi)
open IGBlueprint.Lib.N9_4Fin (mem_shut)
open IGBlueprint.Lib.N49_3Fin (toH)

/-- As `N66_2Fin.rawTime`. -/
def rawTime (j : Trg) (t : ℝ≥0) := Function.invFun j.cap t
/-- As `N66_2Fin.globalTime`. -/
def globalTime (j : Trg) (t : ℝ≥0) := j.radialTime (rawTime j t)
/-- As `N66_2Fin.edge`. -/
def edge (j : Trg) (e : Side) (t : ℝ≥0) := j.raw.edge e (rawTime j t)
/-- As `N66_2Fin.opening`. -/
def opening (j : Trg) (t : ℝ≥0) := j.inc (rawTime j t)

section
variable {j : Trg} {q : ℝ≥0}

theorem inc_pt (h : j.inclusion q (j.inc q)) {z : ℂ} (hz : 0 ≤ z.im) :
    pt (value (j.inc q (pt z))) = j.inc q (pt z) ∧ value (j.inc q (pt z)) ∈ closure D := by
  have h1 := h.2.1 (mem_shut.2 hz)
  have h2 : pt (value (j.inc q (pt z))) = j.inc q (pt z) := N17_2Chart.pt_value fun e => pole_not (e ▸ h1)
  refine ⟨h2, ?_⟩
  rw [← h2, N47_2Fin.mem_cdisc] at h1
  rwa [D, closure_ball _ one_ne_zero, mem_closedBall_zero_iff]

/-- The two uniformizations. -/
theorem inc_eq (h : j.inclusion q (j.inc q)) (ha : j.raw.valid) {z : ℂ} (hz : 0 ≤ z.im) :
    toH j.u (radialInv (j.r).W (j.radialTime q) (value (j.inc q (pt z)))) = j.P (j.F (pt (Fi j.raw q z))) := by
  have h1 := h.2.2.2.2 (mem_shut.2 hz)
  have h2 : j.fromD q (j.inc q (pt z)) = toH j.u (radialInv (j.r).W (j.radialTime q) (value (j.inc q (pt z)))) := by
    conv_lhs => rw [← (inc_pt h hz).1]
    rfl
  rw [← h2, ← f_pt ha q hz]
  exact h1

end


/-- The half path of a traversal in the clock of its capacity. -/
def hatX (j : Trg) : HalfPath := ⟨fun t => j.raw.η (rho j.raw t)⟩

/-- **The traversal `j` over the radial path `r`.** -/
structure Trw (r : Radial) (j : Trg) : Prop where
  rad : j.r = r
  whole : N47_2Fin.Whole r
  gen : N23_1Fin.AllGen r.W
  start : r.W 0 = 2 * j.u.arg
  lift : j.X = liftC r
  grow : j.growth

variable {r : Radial} {j : Trg} (h : Trw r j)
include h

theorem Trw.val : j.raw.valid := h.grow.2.2.2.1
theorem Trw.strict : StrictMono j.raw.cap := h.grow.2.2.2.2.1
theorem Trw.surj : Function.Surjective j.raw.cap := h.grow.2.2.2.2.2.2.1

/-- The clock of the capacity as a change of the clock. -/
theorem Trw.iso : ∃ θ : ℝ≥0 ≃o ℝ≥0, ∀ t, θ t = rho j.raw t :=
  ⟨StrictMono.orderIsoOfSurjective _ (rho_strict h.strict h.surj) fun t => ⟨j.raw.cap t, rho_cap h.strict t⟩, fun _ => rfl⟩

theorem Trw.hval : (hatX j).valid := by
  obtain ⟨θ, hθ⟩ := h.iso
  have : hatX j = ⟨fun t => j.raw.η (θ t)⟩ := by unfold hatX; simp only [hθ]
  rw [this]; exact valid_clock h.val θ

/-- The track in the clock of the capacity. -/
theorem Trw.track (t : ℝ≥0) : (hatX j).track t = j.raw.track (rho j.raw t) := by
  obtain ⟨θ, hθ⟩ := h.iso
  ext z; constructor
  · rintro ⟨q, ⟨-, hq⟩, rfl⟩
    exact ⟨rho j.raw q, ⟨bot_le, (rho_strict h.strict h.surj).monotone hq⟩, rfl⟩
  · rintro ⟨q, ⟨-, hq⟩, rfl⟩
    rw [← hθ] at hq
    refine ⟨θ.symm q, ⟨bot_le, θ.symm_apply_le.2 hq⟩, ?_⟩
    show j.raw.η (rho j.raw (θ.symm q)) = _
    rw [← hθ, θ.apply_symm_apply]

theorem Trw.hcap (t : ℝ≥0) : (hatX j).cap t = t := by
  rw [(N44_2Fin.data_congr (h.track t)).2.1]; exact cap_rho h.surj t

theorem Trw.hstrict : StrictMono (hatX j).cap := fun s t hst => by rw [h.hcap, h.hcap]; exact hst

/-- **The radial time in the clock of the lift.** -/
theorem Trw.kap {κ : ℝ≥0 → ℝ} (k : Kap r κ) (q : ℝ≥0) : κ (j.radialTime q) = j.time q := by
  obtain ⟨g1, -, -, -, -, -, -, -, -, g10, -⟩ := h.grow
  have h1 := tm_mem g1 q
  have h0 : 0 ≤ j.a := by
    show 0 ≤ j.C.first j.X
    exact (N15_4Fin.ft_mem _ _).1
  have hb : j.b ≤ 1 := (N15_4Fin.ft_mem _ _).2
  obtain ⟨s, hs⟩ := k.surj (j.time q) ⟨h0.trans h1.1, h1.2.trans_le hb⟩
  have h2 : j.atGlobal q s := by
    show (j.X.part 0 (j.time q)).map (coverDisk j.u) = (j.r).arc s
    rw [h.rad, ← hs, h.lift]; exact arc_eq h.whole h.gen h.start k s
  have h3 : j.atGlobal q (j.radialTime q) := Classical.epsilon_spec (p := j.atGlobal q) ⟨s, h2⟩
  rw [(g10 q).unique h3 h2, hs]

/-- **The half path traverses the lift.** -/
theorem Trw.tcl : Tcl (Gvl j.F) (lr r) j.C.enter j.C.leave (hatX j) (globalTime j) := by
  obtain ⟨κ, k⟩ := exists_kap h.whole h.gen
  have hk := h.kap k
  have hl : ∀ t, lr r t = j.X.run (κ t) := fun t => by rw [h.lift, k.run]; rfl
  have hr0 := rho_zero h.strict h.val
  have g := h.grow
  obtain ⟨g1, g2, -, -, -, -, -, g8, g9, -, -⟩ := g
  have hen : j.X.run j.a = j.C.enter := N47_2Fin.first_run g2.1
  have hle : j.X.run j.b = j.C.leave := N47_2Fin.first_run g2.2.1
  have ha0 : 0 ≤ j.a := (N15_4Fin.ft_mem _ _).1
  have hb1 : j.b ≤ 1 := (N15_4Fin.ft_mem _ _).2
  have hfa : ∀ x ∈ Icc (0:ℝ) 1, j.X.run x = j.C.enter → j.a ≤ x := fun x hx e => N6_5Fin.first_le hx e
  have hfb : ∀ x ∈ Icc (0:ℝ) 1, j.X.run x = j.C.leave → j.b ≤ x := fun x hx e => N6_5Fin.first_le hx e
  have hkI : ∀ t, κ t ∈ Icc (0:ℝ) 1 := fun t => ⟨kap_nonneg k t, (k.lt t).le⟩
  have ht0 : j.time 0 = j.a := tm_zero
  have hg0 : κ (globalTime j 0) = j.a := by
    show κ (j.radialTime (rho j.raw 0)) = _
    rw [hr0, hk, ht0]
  have hm : StrictMono (globalTime j) := g8.comp (rho_strict h.strict h.surj)
  refine ⟨hm, g9.comp (rho_cont h.strict h.surj), ?_, fun t => ?_, h.hval, h.hcap, fun s => ⟨?_, fun ⟨⟨t, hts, h1⟩, h2⟩ => ?_⟩⟩
  · refine le_antisymm (le_csInf ⟨globalTime j 0, ?_⟩ fun t ht => ?_) (csInf_le (OrderBot.bddBelow _) ?_)
    · show lr r _ = _; rw [hl, hg0, hen]
    · have ht' : lr r t = j.C.enter := ht
      rw [hl] at ht'
      rw [← k.mono.le_iff_le, hg0]; exact hfa _ (hkI t) ht'
    · show lr r _ = _; rw [hl, hg0, hen]
  · show j.raw.η (rho j.raw t) = Gvl j.F (lr r (j.radialTime (rho j.raw t)))
    rw [hl, hk]; rfl
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨globalTime j 0, hm ht, by rw [hl, hg0, hen]⟩, fun t' ht' e => ?_⟩
    rw [hl] at e
    have h1 := hfb _ (hkI t') e
    have h2 : κ t' ≤ j.time (rho j.raw t) := by rw [← hk]; exact k.mono.monotone ht'
    exact absurd (h1.trans h2) (not_le.2 (tm_mem g1 _).2)
  · rw [hl] at h1
    have h3 : j.a < κ s := (hfa _ (hkI t) h1).trans_lt (k.mono hts)
    have h4 : κ s < j.b := by
      by_contra hn
      have hn := not_lt.1 hn
      obtain ⟨t', ht'⟩ := k.surj j.b ⟨ha0.trans g1.le, hn.trans_lt (k.lt s)⟩
      refine h2 t' (k.mono.le_iff_le.1 (by rw [ht']; exact hn)) ?_
      rw [hl, ht', hle]
    obtain ⟨q, hq⟩ := tm_surj g1 ⟨h3.le, h4⟩
    have hq0 : 0 < q := pos_iff_ne_zero.2 fun e => by rw [e, tm_zero] at hq; exact h3.ne hq
    refine ⟨j.raw.cap q, ?_, ?_⟩
    · rw [← h.strict.lt_iff_lt] at hq0
      rwa [N29_4Fin.cap_zero h.val] at hq0
    · show j.radialTime (rho j.raw (j.raw.cap q)) = s
      rw [rho_cap h.strict]
      exact k.mono.injective ((hk q).trans hq)

end IGBlueprint.Lib.N72_6Fin.Gra
