import IGBlueprint.Lib.N72_5FinSec
import IGBlueprint.Lib.N72_5FinHgt
import IGBlueprint.Lib.N72_5FinFeq

/-!
# Node 72.5, the step of the walks

`walkStep`: at a dense set of times before the full fusion the lifted path has a band whose sides are pieces of tested walks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate NNReal Real Classical

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N6_3Nest IGBlueprint.Lib.N72_2Fin.Fo
open IGBlueprint.Lib.N47_2Fin (slitField)

/-- An open set of the sphere which cuts the window of the walk from the half-plane, and holds the closed part too. -/
theorem exists_ambient (n : ℕ) (x : ℝ) : ∃ O : Region, IsOpen O ∧ onSphere (Vw n x) = O ∩ half ∧
    ∀ y ∈ closure half, ‖mE (fr x y)‖ < rn n → y ∈ O := by
  have h1 : ContinuousOn (fun y => mE (fr x y)) (closure half) := mE_cont.comp (turn_fr x).cont.continuousOn (turn_fr x).maps'
  obtain ⟨O, hO, h2⟩ := continuousOn_iff'.1 h1 (ball 0 ((2 * rn n + 1) / 3)) isOpen_ball
  have h3 : ∀ y ∈ closure half, y ∈ O ↔ ‖mE (fr x y)‖ < (2 * rn n + 1) / 3 := fun y hy => by
    have h4 := Set.ext_iff.1 h2 y
    rw [mem_inter_iff, and_iff_left hy, mem_inter_iff, and_iff_left hy, mem_preimage, mem_ball_zero_iff] at h4
    exact h4.symm
  refine ⟨O, hO, ?_, fun y hy h => (h3 y hy).2 (h.trans (r2_lt n).1)⟩
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [points_Vw] at hz
    have hh : pt z ∈ half := ⟨z, hz.1, rfl⟩
    exact ⟨(h3 _ (subset_closure hh)).2 hz.2, hh⟩
  · rintro ⟨hy, z, hz, rfl⟩
    refine ⟨z, ?_, rfl⟩
    rw [points_Vw]
    exact ⟨hz, (h3 _ (subset_closure ⟨z, hz, rfl⟩)).1 hy⟩

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {t : ℝ≥0} {e : ℝ} {l : List ℂ} {M c : ℝ} {n : ℕ} {a b : ℂ → ℝ}
  {g : HField} {d : Candidate} {σ : ℝ}

/-- The end of the walk stays in the window. -/
theorem Pic.stay (h : Pic p S x t e l M c n a b g d σ) (s : Side) {q₀ : ℝ} (hq : q₀ ∈ Ico (0 : ℝ) 1)
    (h2 : (lc d p.K (vw p e l M c n) g s).part q₀ 1 = (d.walks p.K (vw p e l M c n) g s).map (d.slit p.K (vw p e l M c n) g).state.chart) :
    ∀ o ∈ Icc q₀ 1, ‖mE (fr d.x ((lc d p.K (vw p e l M c n) g s).run o))‖ < rn n := fun o ho => by
  set v := vw p e l M c n with hv
  set R := lc d p.K v g s with hR
  obtain ⟨b1, -, -⟩ := h.chd.band h.sub
  rw [h.sig] at b1
  obtain ⟨-, -, -, -, -, -, b2, -⟩ := b1
  have hRc : R.trace ⊆ closure half := h.chd.sub s
  have h4 : R.run o ∈ (R.part q₀ 1).trace := by rw [N15_1.trace_part R hq.1 hq.2.le le_rfl]; exact ⟨o, ho, rfl⟩
  have h5 : fr d.x (R.run o) ∈ (sd d p.K v g s).trace := by
    unfold sd
    rw [← h2, N7_1C.trace_map _ (turn_fr d.x).cont]
    exact mem_image_of_mem _ h4
  have h6 := (b2 s).1 h5
  rw [N15_1.trace_part _ le_rfl h.pos.le h.lt.le] at h6
  obtain ⟨u, hu, h7⟩ := h6
  obtain ⟨ζ, hζ, h8⟩ := h.ins u hu
  have h9 : fr d.x (R.run o) = pt (sE ζ) := h7.symm.trans h8
  have hn := (rn_mem n).2
  have hζ1 : ‖ζ‖ < rn n := mem_ball_zero_iff.1 hζ
  have h10 : fr d.x (R.run o) ∈ closure half := (turn_fr d.x).maps' (hRc ⟨o, ⟨hq.1.trans ho.1, ho.2⟩, rfl⟩)
  have h11 : 0 ≤ ζ.im := by
    by_contra hc
    rw [not_le] at hc
    have h12 := sym_sE.up (star ζ) (by rw [mem_ball_zero_iff, norm_star]; linarith) (by simpa using hc)
    rw [sym_sE.conj_eq (mem_ball_zero_iff.2 (hζ1.trans hn))] at h12
    rw [h9] at h10
    have h13 : 0 ≤ (sE ζ).im := N47_2FinLaw.cl_iff.1 (N47_2FinLaw.cl_of_pt h10)
    have h14 : (star (sE ζ)).im = -(sE ζ).im := by simp
    rw [h14] at h12; linarith
  rw [h9, mE_sE ⟨h11, (hζ1.trans hn).le⟩ (hζ1.trans hn)]
  exact hζ1

/-- **The sides are pieces of tested walks.** -/
theorem Pic.tested (h : Pic p S x t e l M c n a b g d σ) : Tested p S x (upX p e l M c n g σ) (upW p e l M c n g d) := by
  refine ⟨h.enc, fun s r hr => ?_⟩
  have hF := h.frm
  have hs := hF.slt
  have hd := h.chd
  have hK : 4 < p.K := hF.good.1
  set v := vw p e l M c n with hv
  obtain ⟨A, hA, hA1, hA2, hA3⟩ := hs.exists_turn
  obtain ⟨q₀, γ, hT, e1, e2⟩ := h.side s
  have hst := h.stay s hT.mem e2
  have hleg : N72_2Fin.Ch.Leg d v := ⟨hF.legal, hd.e⟩
  have hhalf : halfChord (lc d p.K v g s) := ⟨hd.beg s, hd.fin s, hd.sub s⟩
  -- the parameter
  obtain ⟨q, hq, rfl⟩ : ∃ q ∈ Icc q₀ 1, γ q = r := by
    have := intermediate_value_Icc hT.mem.2.le hT.cont
    rw [hT.zero, hT.one] at this
    exact this ⟨hr.1.le, hr.2.le⟩
  have hq1 : q < 1 := hq.2.lt_of_ne fun h1 => by rw [h1, hT.one] at hr; exact lt_irrefl _ hr.2
  obtain ⟨w, hw⟩ := exists_between hq1
  have hwI : w ∈ Icc q₀ 1 := ⟨hq.1.trans hw.1.le, hw.2.le⟩
  have h1I : (1 : ℝ) ∈ Icc q₀ 1 := ⟨hT.mem.2.le, le_rfl⟩
  refine ⟨γ w, ⟨hT.mono hq hwI hw.1, by rw [← hT.one]; exact hT.mono hwI h1I hw.2⟩, ?_⟩
  obtain ⟨O, hO, hO1, hO2⟩ := exists_ambient n d.x
  refine ⟨Lc (el e l n) '' half, fc (el e l n) d.x, fun y => A (zt d.x y, zt d.x y), bs d p.K v, lp d s, O, Vw n d.x, slitField d p.K g,
    hs.fc_chart d.x, image_subset_iff.2 hs.mapsO, hs.cone_inj.mono (image_mono subset_closure), hs.fc_lift d.x hA hA1, bs_valid d p.K v,
    lp_valid hd.val s, lp_permits hK hleg hd.val s, fun y hy u hf _ => ?_, fun y u hf hm => (hF.hgt hd.e hf).1 hm, hO, hO1, hd.tst s,
    h.field_eq hA hA1 hA3, d.plan.length, by simp [lp], fun i hi => ?_, ?_⟩
  · obtain ⟨k1, k2⟩ := (hF.hgt hd.e hf).2 hy
    obtain ⟨k3, k4⟩ := Slt.fc_edge d.x hA hA3 k1
    refine ⟨k4, ?_⟩
    rw [k2]
    show _ = _ - _ * A (zt d.x y, zt d.x y)
    rw [k3]; ring
  · have h3 : i = foreverTurn s.θ s := by
      unfold lp at hi; rw [List.drop_left] at hi; exact List.mem_singleton.1 hi
    rw [h3]; show s.θ = s.θ + π - π; ring
  · have h3 : (lp d s).take d.plan.length = d.plan := by unfold lp; exact List.take_left
    simp only [h3]
    refine ⟨q₀, ⟨hT.mem.1, hT.mem.2.le⟩, q, hq, w, ⟨hw.1.le, hw.2.le⟩, e1, ?_, (hT.part q hq w ⟨hw.1.le, hw.2.le⟩).symm, ?_⟩
    · show ((lc d p.K v g s).part q w).trace ⊆ O
      rw [N15_1.trace_part _ (hT.mem.1.trans hq.1) hw.1.le hw.2.le]
      rintro _ ⟨o, ho, rfl⟩
      exact hO2 _ (hd.sub s ⟨o, ⟨(hT.mem.1.trans hq.1).trans ho.1, ho.2.trans hw.2.le⟩, rfl⟩) (hst o ⟨hq.1.trans ho.1, ho.2.trans hw.2.le⟩)
    · exact secants hs (hd.smp s) hhalf hT (fun o ho => (hst o ho).trans (rn_mem n).2) hA hA1 hA2 q ⟨hq.1, hq1⟩ w ⟨hw.1, hw.2.le⟩

/-- **The step of the walks**, open in 42.2 only. -/
theorem walkStep (h42 : N72_2Fin.Open42_2L) : WalkStep := fun p hp S hS => by
  filter_upwards [pic_ae h42 hp hS] with x hx s t hst ht
  obtain ⟨v, hv, e, l, M, c, n, a, b, g, d, σ, h⟩ := hx.2 s t hst ht
  exact ⟨v, hv, _, _, h.liftAt, h.tested⟩

end IGBlueprint.Lib.N72_5Fin
