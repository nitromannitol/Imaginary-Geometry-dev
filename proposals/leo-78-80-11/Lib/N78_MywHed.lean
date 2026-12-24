import IGBlueprint.Lib.N78_MywCod
import IGBlueprint.Lib.N78_MywLns
import IGBlueprint.Lib.N78_MxyMea

/-!
# Node 78.1, `HeadStep`: the stop at the end of the stub

`B` is the path of the pair `x`, `B'` that of a witness: the same chords in all lenses but the `i`th one. `first`: the path before the lens. `stopAt σ`: `none` if the
capacity `σ` is reached before the lens, else the capacity stop of `N78_MywCod`. `head_main`: it cuts the chord of `B'` in the lens at the end of the stub of `B'`.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Myw

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Muf IGBlueprint.Lib.N78_Mxt
open IGBlueprint.Lib.N78_Mxy (look)
open IGBlueprint.Lib.N78_Mxf (Stop)
open IGBlueprint.Lib.N78_SlnFin (phys)
open IGBlueprint.Lib.N29_5Fin (lineArc lt pk)
open IGBlueprint.Lib.N77_5Second (Span)
open IGBlueprint.Lib.N77_5FinFst.Len (ex ex_mid ex_zero ex_one Clk exists_clk inv ChT)

local notation "I" => unitInterval

theorem ex_ne_pole {b : Passage} {y : ℝ} (hy : y ∈ I) (h1 : y < 1) : ex b y ≠ pole := by
  rcases hy.1.eq_or_lt with rfl | h0
  · rw [ex_zero]; exact OnePoint.coe_ne_infty _
  · rw [ex_mid ⟨h0, h1⟩]; exact OnePoint.coe_ne_infty _

/-- The path before the lens. -/
structure First (F B : Curve) (i : lensIdx F) (s : ℝ) (c₀ : Curve) : Prop where
  fits : Fits (look (Lf F i)) c₀
  trace : c₀.trace = ex (lf F B) '' Icc 0 s

theorem first {F B : Curve} (ho : Ov F B) {i : lensIdx F} {s t : ℝ} (S : Span (Lf F i) (lf F B) s t) : ∃ c₀, First F B i s c₀ := by
  obtain ⟨φ, ψ, hc⟩ := exists_clk ho.2.1
  have hc : Clk B (lf F B) φ ψ := hc
  have ht := part_trace hc S.s0
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  refine ⟨B.part 0 (φ s), ⟨look_cont' ho, N78_Mxy.look_meas (look_cont' ho), ?_, ?_, ?_⟩, ht⟩
  · rw [N60_4Fin.part_start, ← hc.zero, hc.run 0 h0, ex_zero]
  · rw [N60_4Fin.part_finish, hc.run s S.s0, look_zero S]
  · rw [ht]
    rintro ⟨u, hu, e⟩
    exact ex_ne_pole ⟨hu.1, hu.2.trans S.s0.2⟩ (hu.2.trans_lt (S.lt.trans_le S.t1.2)) e

open Classical in
/-- **The stop.** -/
def stopAt {f : Sph → Sph} {c₀ : Curve} (h : Fits f c₀) (s σ : ℝ) : Stop :=
  if s = 0 ∨ N77_5RayCode.cap (K₀ h) < σ then some (stop (Dc h σ) ()) else none

theorem stopAt_good {f : Sph → Sph} {c₀ : Curve} (h : Fits f c₀) (s σ : ℝ) : (stopAt h s σ).good := by
  unfold stopAt
  split_ifs
  · exact ⟨stop_valid (code h σ) (), stop_c0 (code h σ) ()⟩
  · trivial

section Main

variable {F B' : Curve} (G : Good F B') {i : lensIdx F}
include G

omit G in
/-- The chord up to a time. -/
theorem chord_im {s t : ℝ} {χ : ℝ → ℝ} (H : ChT (lensPart F (Lf F i) B') (Lf F i) (lf F B') s t χ) {κ : ℝ} (hκ : κ ∈ Icc s t) :
    (lensPart F (Lf F i) B').run '' Icc 0 (χ κ) = (fun u => inv (Lf F i) (pt (lineArc (lf F B').pos u))) '' Icc s κ := by
  have hs : s ∈ Icc s t := ⟨le_rfl, hκ.1.trans hκ.2⟩
  ext z
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨u, hu, rfl⟩ := H.surj r ⟨hr.1, hr.2.trans (H.mem κ hκ).2⟩
    exact ⟨u, ⟨hu.1, (H.mono.le_iff_le hu hκ).1 hr.2⟩, (H.run u hu).symm⟩
  · rintro ⟨u, hu, rfl⟩
    have hu' : u ∈ Icc s t := ⟨hu.1, hu.2.trans hκ.2⟩
    exact ⟨χ u, ⟨(H.mem u hu').1, H.mono.monotoneOn hu' hκ hu.2⟩, H.run u hu'⟩

theorem look_im {s t : ℝ} (S : Span (Lf F i) (lf F B') s t) {κ : ℝ} (hκ : κ ∈ Icc s t) :
    look (Lf F i) '' ((fun u => inv (Lf F i) (pt (lineArc (lf F B').pos u))) '' Icc s κ) = ex (lf F B') '' Icc s κ := by
  rw [image_image]
  exact image_congr fun u hu => (place G.ov S ⟨hu.1, hu.2.trans hκ.2⟩).2

/-- The stub ends in the lens: its piece of the chord is in the code. -/
theorem in_code (hF : Full F) {c₀ : Curve} {s t σ τ : ℝ} {φ ψ χ : ℝ → ℝ} (S : Span (Lf F i) (lf F B') s t) (P : Tp F B' σ τ φ ψ) (h : Fits (look (Lf F i)) c₀)
    (htr : c₀.trace = ex (lf F B') '' Icc 0 s) (H : ChT (lensPart F (Lf F i) B') (Lf F i) (lf F B') s t χ) (hτ : τ ∈ Ioo s t) :
    ((), (lensPart F (Lf F i) B').part 0 (χ τ)) ∈ Dc h σ := by
  set X := lensPart F (Lf F i) B' with hX
  have hC := chord G hF i
  have hs : s ∈ Icc s t := ⟨le_rfl, S.lt.le⟩
  have hτ' := Ioo_subset_Icc_self hτ
  have hv := H.mem τ hτ'
  have v0 : 0 < χ τ := by have := H.mono hs hτ' hτ.1; rwa [H.lo] at this
  have hL : 0 < N1_1.Lc X := N1_1.Lc_pos_of_ne (by rw [hX, hC.2.1, hC.2.2.1]; exact OnePoint.coe_ne_infty _)
  have hr : ∀ r ∈ I, χ τ * r ∈ I := fun r hr => unitInterval.mul_mem hv hr
  have hex : ∀ r : ℝ, ∃ κ, r ∈ I → κ ∈ Icc s t ∧ χ κ = χ τ * r := fun r => by
    by_cases h1 : r ∈ I
    · obtain ⟨κ, a, b⟩ := H.surj _ (hr r h1); exact ⟨κ, fun _ => ⟨a, b⟩⟩
    · exact ⟨0, fun h2 => (h1 h2).elim⟩
  choose κ hκ using hex
  have one : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have k1 : κ 1 = τ := H.mono.injOn (hκ 1 one).1 hτ' (by rw [(hκ 1 one).2, mul_one])
  have kI : ∀ u ∈ Icc s t, u ∈ I := fun u hu => ⟨S.s0.1.trans hu.1, hu.2.trans S.t1.2⟩
  have kle : ∀ r ∈ Ioo (0 : ℝ) 1, κ r < τ := fun r h1 => by
    have h2 := hκ r (Ioo_subset_Icc_self h1)
    rw [← H.mono.lt_iff_lt h2.1 hτ', h2.2]
    exact mul_lt_of_lt_one_right v0 h1.2
  have klo : ∀ r ∈ Ioc (0 : ℝ) 1, s < κ r := fun r h1 => by
    have h2 := hκ r (Ioc_subset_Icc_self h1)
    rw [← H.mono.lt_iff_lt hs h2.1, h2.2, H.lo]
    exact mul_pos v0 h1.1
  have yr : ∀ r ∈ I, (X.part 0 (χ τ)).run '' Icc 0 r = X.run '' Icc 0 (χ τ * r) := fun r h1 => by
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [N1_1.part_run X hv ⟨hu.1, hu.2.trans h1.2⟩]
      exact ⟨_, ⟨mul_nonneg hv.1 hu.1, mul_le_mul_of_nonneg_left hu.2 hv.1⟩, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      have h2 : u / χ τ ∈ Icc 0 r := ⟨div_nonneg hu.1 hv.1, (div_le_iff₀' v0).2 hu.2⟩
      exact ⟨_, h2, by rw [N1_1.part_run X hv ⟨h2.1, h2.2.trans h1.2⟩, mul_div_cancel₀ _ v0.ne']⟩
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  refine mem_code h G.pr G.st (θ := fun r => φ (κ r)) ?_ ?_ ?_ (fun r h1 => ⟨?_, ?_⟩) (fun r h1 => ?_) ?_
  · rw [N1_1.part_run X hv h0, mul_zero]; exact hC.2.1
  · rw [N1_1.Lc_part _ hv]; exact mul_pos v0 hL
  · rw [show (X.part 0 (χ τ)).trace = (X.part 0 (χ τ)).run '' Icc 0 1 from rfl, yr 1 one, mul_one, chord_im H hτ']
    rintro _ ⟨u, hu, rfl⟩
    exact (place G.ov S ⟨hu.1, hu.2.trans hτ'.2⟩).1
  · have h2 := (hκ r (Ioc_subset_Icc_self h1)).1
    have a0 : 0 < κ r := S.s0.1.trans_lt (klo r h1)
    have a1 : κ r < 1 := by
      rcases h1.2.eq_or_lt with rfl | h3
      · rw [k1]; exact P.mem.2
      · exact (kle r ⟨h1.1, h3⟩).trans P.mem.2
    have b0 := P.clk.mono h0 (kI _ h2) a0
    have b1 := P.clk.mono (kI _ h2) one a1
    rw [P.clk.zero] at b0
    rw [P.clk.one] at b1
    exact ⟨b0, b1⟩
  · have h2 := hκ r (Ioc_subset_Icc_self h1)
    rw [yr r (Ioc_subset_Icc_self h1), ← h2.2, chord_im H h2.1, look_im G S h2.1, htr, part_trace P.clk (kI _ h2.1), ← image_union,
      Icc_union_Icc_eq_Icc S.s0.1 h2.1.1]
  · show φ (κ r) < φ (κ 1)
    rw [k1]
    exact P.clk.mono (kI _ (hκ r (Ioo_subset_Icc_self h1)).1) (kI _ hτ') (kle r h1)
  · show φ (κ 1) = _
    rw [k1, P.cap]

/-- The capacity before the lens decides whether the stub ends before the lens. -/
theorem before_iff {c₀ : Curve} {s t σ τ : ℝ} {φ ψ : ℝ → ℝ} (S : Span (Lf F i) (lf F B') s t) (P : Tp F B' σ τ φ ψ) (h : Fits (look (Lf F i)) c₀)
    (htr : c₀.trace = ex (lf F B') '' Icc 0 s) : (s = 0 ∨ N77_5RayCode.cap (K₀ h) < σ) ↔ s < τ := by
  rcases S.s0.1.eq_or_lt with rfl | hs
  · exact ⟨fun _ => P.mem.1, fun _ => Or.inl rfl⟩
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have one : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have b0 := P.clk.mono h0 S.s0 hs
  have b1 := P.clk.mono S.s0 one (S.lt.trans_le S.t1.2)
  rw [P.clk.zero] at b0
  rw [P.clk.one] at b1
  obtain ⟨σ', e⟩ := time_cap G.st ⟨b0, b1⟩
  have hK : pt '' (K₀ h : Set ℂ) = (B'.part 0 ((coordinateRay B').capTime B' σ')).trace := by
    rw [e, part_trace P.clk S.s0, ← htr]
    show pt '' ((fun t => value (c₀.run t)) '' I) = c₀.run '' I
    rw [image_image]
    exact image_congr fun u hu => pt_value fun k => h.pole ⟨u, hu, k⟩
  obtain ⟨k1, k2⟩ := cap_prefix G.pr G.st hK
  rw [N77_5RayCode.cap_eq k1, k2, or_iff_right hs.ne', ← G.st.2.2.2.1.lt_iff_lt, e, ← P.cap, P.clk.mono.lt_iff_lt S.s0 (Ioo_subset_Icc_self P.mem)]

/-- **The stop cuts the chord at the end of the stub.** -/
theorem head_main (hF : Full F) {c₀ : Curve} {s₀ s t σ : ℝ} (S : Span (Lf F i) (lf F B') s t) (h : Fits (look (Lf F i)) c₀) (htr : c₀.trace = ex (lf F B') '' Icc 0 s)
    (hz : s₀ = 0 ↔ s = 0) {U : Set Sph} {θ : ℝ} (hθ : θ ∈ Ioo s t) (hU : ex (lf F B') θ ∉ U) (hS : (orderedPrefix B' σ).trace ⊆ U)
    (htip : (orderedPrefix B' σ).finish ∉ F.trace) :
    {z ∈ half | look (Lf F i) z ∈ (orderedPrefix B' σ).trace} = ((stopAt h s₀ σ).head (lensPart F (Lf F i) B')).trace ∩ half ∧
    (stopAt h s₀ σ ≠ none → look (Lf F i) ((stopAt h s₀ σ).head (lensPart F (Lf F i) B')).finish = (orderedPrefix B' σ).finish) ∧
    (stopAt h s₀ σ = none ∨ ∃ T : PrefixStop, stopAt h s₀ σ = some T ∧ lensPart F (Lf F i) B' ∈ T.live ∧
      (∀ z ∈ (T.cut (lensPart F (Lf F i) B')).trace, z ≠ pole ∧ look (Lf F i) z ∈ (orderedPrefix B' σ).trace) ∧
      (T.cut (lensPart F (Lf F i) B')).finish ∈ half) := by
  obtain ⟨τ, φ, ψ, P⟩ := exists_tp G σ
  have hτI := Ioo_subset_Icc_self P.mem
  have hstub : (orderedPrefix B' σ).trace = ex (lf F B') '' Icc 0 τ := by rw [P.stub, part_trace P.clk hτI]
  have hb := before_iff G S P h htr
  rw [← hz] at hb
  -- a point of the half plane on the stub
  have key : ∀ z ∈ half, ∀ u ∈ Icc 0 τ, ex (lf F B') u = look (Lf F i) z → u ∈ Ioo s t ∧ inv (Lf F i) (pt (lineArc (lf F B').pos u)) = z := by
    intro z hzh u hu e
    have huI : u ∈ I := ⟨hu.1, hu.2.trans hτI.2⟩
    obtain ⟨a1, a2⟩ := mem_time G.ov S huI (e ▸ look_phys hzh)
    refine ⟨a1, look_inj (i := i) G.ov a2 hzh ?_⟩
    rw [(place G.ov S (Ioo_subset_Icc_self a1)).2, e]
  by_cases hc : s₀ = 0 ∨ N77_5RayCode.cap (K₀ h) < σ
  · have e0 : stopAt h s₀ σ = some (stop (Dc h σ) ()) := ite_eq_left hc
    have hsτ := hb.1 hc
    have hτθ : τ < θ := not_le.1 fun hle => hU (hS (by rw [hstub]; exact ⟨θ, ⟨S.s0.1.trans hθ.1.le, hle⟩, rfl⟩))
    have hτ : τ ∈ Ioo s t := ⟨hsτ, hτθ.trans hθ.2⟩
    have hτ' := Ioo_subset_Icc_self hτ
    have hs : s ∈ Icc s t := ⟨le_rfl, S.lt.le⟩
    have hh := (mem_time G.ov S hτI (time_phys G.ov S hτ' (by rw [← P.fin]; exact htip))).2
    obtain ⟨χ, H⟩ := N77_5FinFst.Len.exists_cht (fam G.ov hF) (lift G.ov) S
    have H : ChT (lensPart F (Lf F i) B') (Lf F i) (lf F B') s t χ := H
    have hv := H.mem τ hτ'
    have hD := in_code G hF S P h htr H hτ
    set X := lensPart F (Lf F i) B' with hX
    have hhit : X ∈ (stop (Dc h σ) ()).hits := ⟨_, hv, hD⟩
    have hcut : (stop (Dc h σ) ()).cut X = X.part 0 (χ τ) := by rw [cut_eq, tim_eq (code h σ) hv hD]
    have htrc : (X.part 0 (χ τ)).trace = (fun u => inv (Lf F i) (pt (lineArc (lf F B').pos u))) '' Icc s τ := by
      rw [N15_1.trace_part _ le_rfl hv.1 hv.2, chord_im H hτ']
    have hfin : (X.part 0 (χ τ)).finish = inv (Lf F i) (pt (lineArc (lf F B').pos τ)) := by rw [N60_4Fin.part_finish, H.run τ hτ']
    have hhead : (stopAt h s₀ σ).head X = X.part 0 (χ τ) := by
      rw [e0]
      exact (ite_eq_left hhit).trans hcut
    have hin : ∀ z ∈ (X.part 0 (χ τ)).trace, z ≠ pole ∧ look (Lf F i) z ∈ (orderedPrefix B' σ).trace := by
      rw [htrc, hstub]
      rintro _ ⟨u, hu, rfl⟩
      have hp := (place G.ov S ⟨hu.1, hu.2.trans hτ'.2⟩).2
      refine ⟨fun k => ?_, by rw [hp]; exact ⟨u, ⟨S.s0.1.trans hu.1, hu.2⟩, rfl⟩⟩
      have hut : u < t := hu.2.trans_lt hτ.2
      have h1 := H.mono ⟨hu.1, hut.le⟩ ⟨S.lt.le, le_rfl⟩ hut
      have k : inv (Lf F i) (pt (lineArc (lf F B').pos u)) = pole := k
      rw [← H.run u ⟨hu.1, hut.le⟩] at k
      have hC := chord G hF i
      have h2 := H.simple (H.mem u ⟨hu.1, hut.le⟩) ⟨zero_le_one, le_rfl⟩ (k.trans hC.2.2.1.symm)
      rw [H.hi, h2] at h1
      exact lt_irrefl _ h1
    refine ⟨?_, fun _ => ?_, Or.inr ⟨_, e0, ⟨hhit, fun k => ?_⟩, by rw [hcut]; exact hin, by rw [hcut, hfin]; exact hh⟩⟩
    · rw [hhead]
      ext z
      constructor
      · rintro ⟨hzh, hzS⟩
        rw [hstub] at hzS
        obtain ⟨u, hu, e⟩ := hzS
        obtain ⟨a1, a2⟩ := key z hzh u hu e
        exact ⟨by rw [htrc]; exact ⟨u, ⟨a1.1.le, hu.2⟩, a2⟩, hzh⟩
      · rintro ⟨hz1, hzh⟩
        exact ⟨hzh, (hin z hz1).2⟩
    · rw [hhead, hfin, (place G.ov S hτ').2, P.fin]
    · rw [hcut] at k
      have hC := chord G hF i
      have k1 : (X.part 0 (χ τ)).finish = X.finish := by rw [k]
      rw [hfin, show X.finish = pole from hC.2.2.1] at k1
      rw [k1] at hh
      exact pole_not_half hh
  · have e0 : stopAt h s₀ σ = none := ite_eq_right hc
    have hsτ : τ ≤ s := not_lt.1 fun k => hc (hb.2 k)
    refine ⟨?_, fun k => (k e0).elim, Or.inl e0⟩
    rw [e0]
    refine (eq_empty_iff_forall_notMem.2 ?_).trans (eq_empty_iff_forall_notMem.2 ?_).symm
    · rintro z ⟨hzh, hzS⟩
      rw [hstub] at hzS
      obtain ⟨u, hu, e⟩ := hzS
      exact absurd (key z hzh u hu e).1.1 (not_lt.2 (hu.2.trans hsτ))
    · rintro z ⟨⟨u, hu, rfl⟩, hzh⟩
      have e1 : (Curve.const (pt 0)).run u = pt 0 := by
        have h1 : (Curve.const (pt 0)).run u ∈ (Curve.const (pt 0)).trace := ⟨u, hu, rfl⟩
        rwa [DefectA06.trace_const] at h1
      change (Curve.const (pt 0)).run u ∈ half at hzh
      rw [e1] at hzh
      exact StrongMarkov.pt_zero_not_mem_half hzh

end Main

end IGBlueprint.Lib.N78_Myw
