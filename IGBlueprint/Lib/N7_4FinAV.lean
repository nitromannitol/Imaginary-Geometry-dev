import IGBlueprint.Lib.N7_4FinAU

/-!
# Node 7.4: the walks and the redraw as measurable families

`KK`: the walks on both sides as a kernel in the line; `K_ae`: it is the frozen family for almost every line.
`Rdk`: the redraw is a kernel on a measurable set of shields. `rdk_one`, `rdk_two`: such kernels exist.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical ProbabilityTheory

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Emb Side1 realPt_mem sign_ne sign_opp realPt_zero)
open IGBlueprint.Lib.N9_4Fin (Btw)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {s : Side} {q : Profile}

/-! ### The walks -/

/-- The walks on one side as a kernel. -/
def SK (k : ℝ) (q : Profile) (s : Side) : Kernel Curve WalkPair :=
  if q.required s then
    ((Kernel.id ×ₖ Upk k s q) ⊗ₖ ((Dnk k s (q.wall s)).comap Prod.snd measurable_snd)).map (wp s)
  else Kernel.const _ (Measure.dirac (alongRay s, (alongRay s).rev))

instance : IsFiniteKernel (SK k q s) := by unfold SK; split_ifs <;> infer_instance

theorem sk_eq (hk : ordinary k) (hq : q.valid) (he : q.endsOK) (hz : q.required s → ∀ i, (q.wall s).diff i ≠ 0)
    {M : Curve} (hM : Line M) (hg : q.required s → M ∈ Gd s) : q.sideKernel k s M = SK k q s M := by
  unfold Profile.sideKernel SK
  by_cases hs : q.required s
  · rw [ite_eq_left hs, ite_eq_left hs]
    refine Measure.ext_of_lintegral _ fun h hh => ?_
    have h1 : Measurable fun p : (Curve × Curve) × Curve => h (wp s p) := hh.comp measurable_wp
    have h2 : Measurable fun p : Curve × Curve => ∫⁻ D, h (wp s (p, D)) ∂Dnk k s (q.wall s) p :=
      Measurable.lintegral_kernel_prod_right' (κ := Dnk k s (q.wall s)) h1
    rw [side_lint hk hq he hs (hz hs) hh hM (hg hs), Kernel.lintegral_map _ measurable_wp _ hh,
      Kernel.lintegral_compProd _ _ _ h1]
    exact (Kernel.lintegral_id_prod h2 _ M).symm
  · rw [ite_eq_right hs, ite_eq_right hs]; rfl

/-- The walks on both sides as a kernel. -/
def KK (k : ℝ) (q : Profile) : Kernel Curve Walks := SK k q .left ×ₖ SK k q .right

/-- **The walks are a measurable family.** -/
theorem K_ae (hk : ordinary k) (hq : q.valid) (he : q.endsOK) (hz : ∀ d, q.required d → ∀ i, (q.wall d).diff i ≠ 0) :
    ∀ᵐ M ∂q.restricted k, q.K k M = KK k q M := by
  filter_upwards [ae_res hk hq he] with M hM
  unfold Profile.K KK
  rw [Kernel.prod_apply, sk_eq hk hq he (hz _) hM.1 (hM.2 _), sk_eq hk hq he (hz _) hM.1 (hM.2 _)]

instance sidek_prob (M : Curve) : IsProbabilityMeasure (q.sideKernel k s M) := by
  have h1 : ∀ u, IsProbabilityMeasure (bufferedWalks k s u M) := fun u => by
    have := N7_1F.isProb_word k (passWord k s (u.inSide (incident M s.sign)))
    unfold bufferedWalks directWalkLaw
    infer_instance
  unfold Profile.sideKernel
  split_ifs
  · exact h1 _
  · infer_instance

instance K_prob (M : Curve) : IsProbabilityMeasure (q.K k M) := by unfold Profile.K; infer_instance

/-! ### The redraw -/

theorem redraw_prob (hk : ordinary k) (hq : q.valid) (S : Shields) : IsProbabilityMeasure (q.redraw k S) := by
  have := (adj_facts hk hq).1
  unfold Profile.redraw betweenLaw inChart
  infer_instance

/-- **The redraw is the kernel `R` on the measurable set `D`** of pairs of chords. -/
structure Rdk (k : ℝ) (q : Profile) (D : Set Shields) (R : Kernel Shields Curve) : Prop where
  meas : MeasurableSet D
  fin : IsFiniteKernel R
  left : ∀ S ∈ D, halfChord S.1
  right : ∀ S ∈ D, halfChord S.2
  eq : ∀ S ∈ D, q.redraw k S = R S

/-- The kernel of chords in a measurable family of charts. -/
theorem exists_chart_kernel (hk : ordinary k) (hq : q.valid) {B : Shields → N3_2.BankMap} (hB : Measurable B) :
    ∃ R : Kernel Shields Curve, IsFiniteKernel R ∧ ∀ S, ∀ f : SphereMap, ContinuousOn f (closure half) → B S = bk f →
      R S = inChart f (adjLaw k (q.redrawWeight k .left) (q.redrawWeight k .right)) := by
  obtain ⟨hp, hsub⟩ := adj_facts hk hq
  set ν := adjLaw k (q.redrawWeight k .left) (q.redrawWeight k .right)
  have hm : Measurable fun p : Shields × Curve => imgB (B p.1, p.2) :=
    measurable_imgB.comp ((hB.comp measurable_fst).prodMk measurable_snd)
  refine ⟨(Kernel.id ×ₖ Kernel.const Shields ν).map fun p => imgB (B p.1, p.2), inferInstance, fun S f hf hS => ?_⟩
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  refine Measure.ext_of_lintegral _ fun h hh => ?_
  have hhm : Measurable fun p : Shields × Curve => h (imgB (B p.1, p.2)) := hh.comp hm
  rw [Kernel.lintegral_map _ hm _ hh, Kernel.lintegral_id_prod hhm, Kernel.const_apply]
  unfold inChart
  rw [lintegral_map' hh.aemeasurable (N17_2Chart.aemeasurable_map hK hf hsub)]
  refine lintegral_congr_ae (hsub.mono fun c hc => ?_)
  show h (imgB (B S, c)) = h (c.map f)
  rw [hS, imgB_bk hf hc]

/-- The chart beyond `L`, with the bank `L` and the free ray. -/
theorem btw_ray {L : Curve} (h : Side1 s L (incident L s.opp.sign)) :
    Btw (mkS s L (alongRay s.opp)).1 (mkS s L (alongRay s.opp)).2 (ret s L) := by
  refine btw_mk h.emb h.ends.1 (N9_3Fin.S1.bank_opp h) ?_
  have := h.base
  rw [Pocket.base, h.side] at this
  exact this.trans (N9_4Fin.ray_open_trace s.opp).symm

/-- The curve of a pair on the side `s`. -/
def sel (s : Side) (S : Shields) : Curve := match s with
  | .left => S.1
  | .right => S.2

theorem measurable_sel : Measurable (sel s) := by cases s; exacts [measurable_fst, measurable_snd]

theorem sel_mk (L R : Curve) : sel s (mkS s L R) = L := by cases s <;> rfl

theorem mk_chords {L R : Curve} (hL : halfChord L) (hR : halfChord R) :
    halfChord (mkS s L R).1 ∧ halfChord (mkS s L R).2 := by
  cases s; exacts [⟨hL, hR⟩, ⟨hR, hL⟩]

/-- The shields with one good shield on the side `s` and the ray on the other side. -/
def D1 (s : Side) : Set Shields :=
  {S | (halfChord (sel s S) ∧ (sel s S).Simple) ∧ sel s S ∈ Gd s.opp ∧ S = mkS s (sel s S) (alongRay s.opp)}

theorem side_of {L : Curve} (h1 : halfChord L) (h2 : L.Simple) (h3 : L ∈ Gd s.opp) :
    Line L ∧ Side1 s L (incident L s.opp.sign) := by
  have hL := line_of h1.1 h1.2.2 h2 h1.2.1
  have h := side1_pk hL h3
  rw [opp_opp] at h
  exact ⟨hL, h⟩

/-- **The redraw against a ray.** -/
theorem rdk_one (hk : ordinary k) (hq : q.valid) (s : Side) : ∃ R, Rdk k q (D1 s) R := by
  have hB : Measurable fun S : Shields => N3_2.wallChart s.opp (sel s S) :=
    (N3_2.measurable_wallChart s.opp).comp measurable_sel
  obtain ⟨R, hR, h⟩ := exists_chart_kernel hk hq hB
  have hch : ∀ S ∈ D1 s, halfChord S.1 ∧ halfChord S.2 := fun S hS => by
    have := mk_chords (s := s) hS.1.1 (N9_4Fin.ray_chord s.opp)
    rwa [← hS.2.2] at this
  refine ⟨R, ?_, hR, fun S hS => (hch S hS).1, fun S hS => (hch S hS).2, fun S hS => ?_⟩
  · have h1 : Measurable fun S : Shields => mkS s (sel s S) (alongRay s.opp) := by
      cases s
      · exact measurable_fst.prodMk measurable_const
      · exact measurable_const.prodMk measurable_snd
    exact (measurable_sel N9_4Fin.measurableSet_chord).inter
      ((measurable_sel (measurableSet_gd _)).inter (measurableSet_eq_fun measurable_id h1))
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hS
    obtain ⟨hL, hsd⟩ := side_of h1 h2 h3
    have hb := btw_ray hsd
    rw [← h4] at hb
    rw [btw_redraw hk hq (hch S ⟨⟨h1, h2⟩, h3, h4⟩).1 (hch S ⟨⟨h1, h2⟩, h3, h4⟩).2 hb]
    refine (h S _ hsd.emb.cont ?_).symm
    have e : bk (N3_2.fillChart (N3_2.wallChart s.opp (sel s S))) = bk (ret s (sel s S)) :=
      bk_congr (wch_eq hL h3)
    exact (bk_fill _).symm.trans e

/-- The usable pairs of shields: the right one, read in the region beyond the left one, is a good line. -/
def D2 : Set Shields :=
  {S | (halfChord S.1 ∧ S.1.Simple) ∧ S.1 ∈ Gd .right ∧ (halfChord (lo .right S) ∧ (lo .right S).Simple) ∧
    lo .right S ∈ Gd .left ∧ imgB (N3_2.wallChart .right S.1, lo .right S) = S.2}

/-- **The redraw between two shields.** -/
theorem rdk_two (hk : ordinary k) (hq : q.valid) : ∃ R, Rdk k q D2 R := by
  obtain ⟨R, hR, h⟩ := exists_chart_kernel hk hq (measurable_gB .right)
  have key : ∀ S ∈ D2, halfChord S.2 ∧ ∃ f, Btw S.1 S.2 f ∧ gB .right S = bk f := fun S hS => by
    obtain ⟨⟨h1, h2⟩, h3, ⟨h4, h5⟩, h6, h7⟩ := hS
    obtain ⟨hL, sL⟩ := side_of (s := .left) h1 h2 h3
    obtain ⟨hR', sR⟩ := side_of (s := .right) h4 h5 h6
    set R' := lo .right S with hR'd
    have e1 : bk (N3_2.fillChart (N3_2.wallChart .right S.1)) = bk (ret .left S.1) := bk_congr (wch_eq hL h3)
    have e2 : R'.map (ret .left S.1) = S.2 := by
      rw [← h7, ← bk_fill (N3_2.wallChart .right S.1), e1, imgB_bk (g := ret .left S.1) sL.emb.cont h4.2.2]
    have eL : Emb (ret .left S.1) := sL.emb
    have eR : Emb (ret .right R') := sR.emb
    have o2 : S.2.openTrace = ret .left S.1 '' R'.openTrace := by rw [← e2, open_map eL h4.2.2 h5]
    obtain ⟨m1, m2, -⟩ := N7_3Fin.map_facts h4.2.2 eL.cont
    refine ⟨?_, ret .left S.1 ∘ ret .right R', ⟨eL.comp eR, ?_, ?_, ?_⟩, ?_⟩
    · rw [← e2]
      exact ⟨by rw [m1, h4.1]; exact sL.ends.1, by rw [m2, h4.2.1]; exact eL.inf, sub_map h4.2.2 eL⟩
    · show ret .left S.1 (ret .right R' (pt 0)) = _
      rw [show ret .right R' (pt 0) = pt 0 from sR.ends.1]; exact sL.ends.1
    · have := sR.base
      rw [Pocket.base, sR.side] at this
      unfold bank
      rw [image_comp, show ret .right R' '' Side.left.physicalRay = Side.left.physicalRay from this]
      exact N9_3Fin.S1.bank_opp sL
    · unfold bank
      rw [image_comp, show ret .right R' '' Side.right.physicalRay = R'.openTrace from N9_3Fin.S1.bank_opp sR, o2]
    · refine bk_congr fun p hp => ?_
      have h8 : N3_2.fillChart (N3_2.wallChart .left R') p = ret .right R' p := wch_eq hR' h6 hp
      show N3_2.fillChart (N3_2.wallChart .right S.1) (N3_2.fillChart (N3_2.wallChart .left R') p) = _
      rw [h8]
      exact wch_eq hL h3 (eR.maps hp)
  refine ⟨R, ?_, hR, fun S hS => hS.1.1, fun S hS => (key S hS).1, fun S hS => ?_⟩
  · have hl : Measurable (lo .right) := measurable_lo .right
    exact (measurable_fst N9_4Fin.measurableSet_chord).inter ((measurable_fst (measurableSet_gd _)).inter
      ((hl N9_4Fin.measurableSet_chord).inter ((hl (measurableSet_gd _)).inter (measurableSet_eq_fun
        (measurable_imgB.comp (((N3_2.measurable_wallChart _).comp measurable_fst).prodMk hl)) measurable_snd))))
  · obtain ⟨h2, f, hf, e⟩ := key S hS
    rw [btw_redraw hk hq hS.1.1 h2 hf]
    exact (h S f hf.emb.cont e).symm

end IGBlueprint.Lib.N7_4Fin
