import IGBlueprint.Lib.N11_4SdpTls
import IGBlueprint.Lib.N11_4RdlMeas

/-!
# Node 11.4, the departure of a walk: the box of the shield and the record of the middle

`side_same`: two middles of the test with one record have the box of the shield on the same side. `meets_iff`: the lane of a walk meets the box
if and only if the box lies on the side of the walk. `exists_seen`: a Borel set of records which says whether this is so. So nothing is asked of
the labels about the order of the shield and the middle.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N11_4Sdp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdl IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sdj

variable {A : Scheme} {Φ : Strand A} {x x' y : Curve} {Dm : ℝ}

/-- The box of the shield, in the strip. -/
def Kb (Φ : Strand A) : Set Sph := {z | zm Φ.J₀.e (Φ.J₀.deep Φ.D₀) z ∈ (Φ.J₀.A.edge Φ.J₀.h Φ.s).B.area}

theorem zm_onto (e : End) (h : ℝ) (q : Sph) : ∃ z, zm e h z = q := ⟨dilation (Real.exp (e.sign * h)) q, N11_4Rdn.zm_dil e h q⟩

theorem zm_pre {e : End} {h : ℝ} {K : Set Sph} (hK : IsPreconnected K) : IsPreconnected {z | zm e h z ∈ K} := by
  have e1 : {z | zm e h z ∈ K} = dilation (Real.exp (e.sign * h)) '' K := by
    ext z
    constructor
    · exact fun hz => ⟨_, hz, dil_cancel _ z⟩
    · rintro ⟨q, hq, rfl⟩
      show zm e h _ ∈ K
      rw [show zm e h (dilation (Real.exp (e.sign * h)) q) = q from N11_4Rdn.zm_dil e h q]; exact hq
  rw [e1]
  exact hK.image _ (N17_2Rev.continuous_dilation (Real.exp_pos _)).continuousOn

section
variable (S : AtBox Φ Dm)
include S

theorem box_valid : (Φ.J₀.A.edge Φ.J₀.h Φ.s).B.valid ∧ (Φ.J₀.A.edge Φ.J₀.h Φ.s).B.area ⊆ band 0 (Φ.J₀.L / 2) :=
  have v := S.based.ok.valid.2.1 Φ.J₀.h Φ.s S.active
  ⟨v.1, v.2.1⟩

theorem kb_pre : IsPreconnected (Kb Φ) := zm_pre (area_pre (box_valid S).1)

omit S in
theorem kb_ne : ∃ p, p ∈ Kb Φ := by
  obtain ⟨p, hp⟩ := zm_onto Φ.J₀.e (Φ.J₀.deep Φ.D₀) ((Φ.J₀.A.edge Φ.J₀.h Φ.s).B.F 0)
  exact ⟨p, show zm Φ.J₀.e (Φ.J₀.deep Φ.D₀) p ∈ (Φ.J₀.A.edge Φ.J₀.h Φ.s).B.area by rw [hp]; exact ⟨0, ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, rfl⟩⟩

theorem kb_half : Kb Φ ⊆ half := fun z hz => by
  have h := dil_half (t := Φ.J₀.e.sign * Φ.J₀.deep Φ.D₀) ((box_valid S).1.2.2 hz)
  rwa [show dilation _ (zm Φ.J₀.e (Φ.J₀.deep Φ.D₀) z) = z from dil_cancel _ z] at h

theorem kb_near {z : Sph} (hz : z ∈ Kb Φ) : zm Φ.J₀.e (Φ.J₀.deep Φ.D₀) z ∈ Φ.J₀.e.near (-(1 * Φ.J₀.L)) :=
  N11_4.band_near _ (by linarith [S.based.ok.pos]) ((box_valid S).2 hz)

theorem deep_eq : Φ.J₀.deep Φ.D₀ = Φ.h Φ.a := S.ok.tied₀.deep.symm

theorem deep_big : 80 * Φ.J₀.L ≤ Φ.J₀.deep Φ.D₀ := by
  rw [deep_eq S, S.based.len]; exact S.geo.deep Φ.a

/-- A middle of the test misses the box. -/
theorem kb_off (hx : x ∈ Φ.mids false) : Disjoint (Kb Φ) x.trace := by
  have hJ := S.based.ok
  have hL := hJ.pos
  obtain ⟨hy, -⟩ := N11_4Wlk.walk_way hJ S.active (S.based.edge Φ.s S.active).choose_spec
  have seat := (N11_4Wlk.walk_seat hJ S.active hy).area
  rw [disjoint_left]
  intro z hz hzx
  refine disjoint_left.1 seat (mid_hold hJ (mid_flank S.based S.ok hx 0 Φ.s) hzx (N11_4Rdn.near_mono (by linarith) (kb_near S hz))) ?_
  exact (N11_4Wlk.shield_area hJ S.active).symm ▸ hz

/-- A connected set from the box to the point `low_l`, off the tails of all middles at the end `e`. -/
theorem tail_way (hD : 40 * Φ.L < Φ.D) (e : End) : ∃ K : Set Sph, IsPreconnected K ∧ Kb Φ ⊆ K ∧ low_l ∈ K ∧
    ∀ x ∈ Φ.mids false, Disjoint K (x.ends (mc Φ) e).trace := by
  have hJ := S.based.ok
  have hL := hJ.pos
  have hd := deep_big S
  by_cases he : e = Φ.a
  · subst he
    obtain ⟨K, k1, k2, k3, k4⟩ := link hJ S.active (S.based.edge Φ.s S.active)
    refine ⟨{z | zm Φ.J₀.e (Φ.J₀.deep Φ.D₀) z ∈ K}, zm_pre k1, fun z hz => k2 hz, k3 (l_not_near (by linarith)), fun x hx => ?_⟩
    rw [disjoint_left]
    intro z hz ht
    have h5 := tail_near S hD hx ht
    have hzx : z ∈ x.trace := (split_mem (mid_split S.geo hD hx)).2 (Or.inl ⟨_, ht⟩)
    exact k4 _ hz h5 (mid_hold hJ (mid_flank S.based S.ok hx 0 Φ.s) hzx (N11_4Rdn.near_mono (by linarith) h5))
  · refine ⟨Far e, far_conn e, fun z hz h => ?_, l_far e, fun x hx => disjoint_left.2 fun z hz ht => hz ((mid_split S.geo hD hx).low e z ht)⟩
    have h1 : z ∈ Φ.J₀.e.near (Φ.J₀.deep Φ.D₀ + -(1 * Φ.J₀.L)) := (zoom_mem_near _ _ _ z).1 (kb_near S hz)
    have h2 : low 0 (Φ.a.turn z) := by
      rw [S.based.at_] at h1
      exact low_mono (by linarith) h1
    exact not_both he h h2

omit S in
/-- What a tail of `x` has in common with a middle of the same record, or with the line, lies in the tail of that one. -/
theorem tail_in (hx : x ∈ Φ.mids false) (P : Split x (mc Φ)) (P' : Split x' (mc Φ)) (hr : x'.betweenCuts (mc Φ) = x.betweenCuts (mc Φ))
    {e : End} {s : Side} {z : Sph} (hz : z ∈ (x.ends (mc Φ) e).trace) (h : z ∈ x'.trace ∪ Bar s) : z ∈ (x'.ends (mc Φ) e).trace := by
  rcases h with h | h
  · rcases (split_mem P').1 h with ⟨e', k⟩ | k
    · by_cases he : e' = e
      · exact he ▸ k
      · exact (not_both he (P'.low e' z k) (P.low e z hz)).elim
    · obtain ⟨q, -, e1, e2⟩ := split_at P e
      obtain ⟨q', m, -, e3⟩ := split_at P' e
      have : z = q' := by rw [e1 z hz (hr ▸ k), e2, e3, hr]
      rw [this]; exact m
  · have hzx : z ∈ x.trace := (split_mem P).2 (Or.inl ⟨e, hz⟩)
    have h0 : z = pt 0 ∨ z = pole := by
      rcases N9_3Fin.trace_split x hzx with k | k | k
      · exact absurd (hx.1.2.2 k) (bar_half s h)
      · exact Or.inl (k.trans hx.1.1.1)
      · exact Or.inr (k.trans hx.1.1.2.1)
    have hl := P.low e z hz
    cases e
    · rw [turn_bottom] at hl
      rw [h0.resolve_right fun k => not_low_pole (k ▸ hl)]
      exact P'.zero_mem
    · rw [turn_top] at hl
      rw [h0.resolve_left fun k => not_low_pole (exch_zero ▸ k ▸ hl)]
      exact P'.pole_mem

/-- **Middles with one record have the box on the same side.** -/
theorem side_same (hD : 40 * Φ.L < Φ.D) (hx : x ∈ Φ.mids false) (hx' : x' ∈ Φ.mids false)
    (hr : x'.betweenCuts (mc Φ) = x.betweenCuts (mc Φ)) {s : Side} {p : Sph} (hp : p ∈ Kb Φ) (h : Sid s x'.trace p) : Sid s x.trace p := by
  have P := mid_split S.geo hD hx
  have P' := mid_split S.geo hD hx'
  have ct : ∀ (c : Curve), IsClosed c.trace := fun c => (N4_1.isCompact_trace c).isClosed
  have kt : ∀ (c : Curve), IsPreconnected c.trace := fun c => isPreconnected_Icc.image _ (N11_3Fin.run_cont c)
  have sub : ∀ e, (x'.ends (mc Φ) e).trace ⊆ x'.trace := fun e z hz => (split_mem P').2 (Or.inl ⟨e, hz⟩)
  have off : ∀ (K : Set Sph) (e : End), (∀ x ∈ Φ.mids false, Disjoint K (x.ends (mc Φ) e).trace) →
      Disjoint K ((x.ends (mc Φ) e).trace ∪ (x'.ends (mc Φ) e).trace) := fun K e k => (k x hx).union_right (k x' hx')
  obtain ⟨K, k1, k2, k3, k4⟩ := tail_way S hD .bottom
  obtain ⟨M, m1, m2, m3, m4⟩ := tail_way S hD .top
  have h1 := sid_swap (ct _) (ct (x.ends (mc Φ) .bottom)) (ct (x'.ends (mc Φ) .bottom)) (sub _) (kt _)
    (fun z hz => tail_in hx P P' hr hz.1 hz.2) h k1 (k2 hp) k3 (off K _ k4)
  have h2 := sid_swap ((ct _).union (ct _)) (ct (x.ends (mc Φ) .top)) (ct (x'.ends (mc Φ) .top)) ((sub _).trans subset_union_left) (kt _)
    (fun z hz => by
      rcases hz.2 with (k | k) | k
      · exact tail_in (s := s) hx P P' hr hz.1 (Or.inl k)
      · exact (not_both (by decide) (P.low _ z hz.1) (P.low _ z k)).elim
      · exact tail_in hx P P' hr hz.1 (Or.inr k)) h1 m1 (m2 hp) m3 (off M _ m4)
  refine h2.mono fun z hz => ?_
  rcases (split_mem P).1 hz with ⟨e, k⟩ | k
  · cases e
    · exact Or.inl (Or.inr k)
    · exact Or.inr k
  · exact Or.inl (Or.inl ((split_mem P').2 (Or.inr (hr ▸ k))))

/-- **A Borel set of records says on which side the box lies.** -/
theorem exists_seen (hD : 40 * Φ.L < Φ.D) (p : Sph) (hp : p ∈ Kb Φ) :
    ∃ V : Set Curve, MeasurableSet V ∧ ∀ x ∈ Φ.mids false, (Sid Φ.s x.trace p ↔ Φ.C.middle Φ.L Φ.D false x ∈ V) := by
  have mf : Measurable fun x : Curve => (read₁ (mc Φ) x).1 := measurable_fst.comp (measurable_read₁ _ (mCut_closed S.geo.val))
  have ef : ∀ x ∈ Φ.mids false, (read₁ (mc Φ) x).1 = Φ.C.middle Φ.L Φ.D false x := fun x hx => congrArg Prod.fst (read_mid hx.1.2.1)
  have mS : MeasurableSet (Φ.mids false) := measurableSet_mTest S.geo.val Φ.C false false
  obtain ⟨V, mV, h1, h2⟩ := exists_sep mf (mS.inter (meas_sid Φ.s p)) mS fun x hx x' hx' e =>
    ⟨hx, side_same S hD hx hx'.1 (by rw [ef x hx, ef x' hx'.1] at e; exact e.symm) hp hx'.2⟩
  exact ⟨V, mV, fun x hx => ⟨fun h => ef x hx ▸ h1 x ⟨hx, h⟩, fun h => (h2 x hx (by rw [ef x hx]; exact h)).2⟩⟩

/-- **The lane of a walk meets the box if and only if the box lies on its side of the middle.** -/
theorem meets_iff (hx : x ∈ Φ.mids false) {t : Side} {φ : SphereMap} {V : Region} (K : Lane Φ.a Φ.s (eta Φ.i Φ.s y) x t φ V) (hy : Before Φ y)
    {p : Sph} (hp : p ∈ Kb Φ) : (V ∩ Kb Φ).Nonempty ↔ Sid Φ.s x.trace p := by
  have L0 := S.geo.pos
  set η := eta Φ.i Φ.s y with hη
  set N := Φ.a.near (Φ.h Φ.a - 20 * Φ.L) with hN
  have flat : η.trace ∩ N ⊆ closure Φ.s.physicalRay := eta_flat S.boxed hy (by linarith)
  have cx : IsClosed x.trace := (N4_1.isCompact_trace x).isClosed
  have xb : ∀ z ∈ x.trace, z ∉ half → z = pt 0 ∨ z = pole := fun z hz h => by
    rcases N9_3Fin.trace_split x hz with k | k | k
    · exact absurd (hx.1.2.2 k) h
    · exact Or.inl (k.trans hx.1.1.1)
    · exact Or.inr (k.trans hx.1.1.2.1)
  have hT : x.trace ∩ halfᶜ ⊆ Bar Φ.s := fun z hz => by
    rcases xb z hz.1 hz.2 with k | k <;> rw [k]
    exacts [bar_zero _, bar_pole _]
  -- a point of the wall in the window
  obtain ⟨w, wη, wN⟩ : ∃ w ∈ η.openTrace, w ∈ N := by
    have cr := N11_3Fin.run_cont (Φ.a.outward η)
    obtain ⟨-, y0, y1⟩ := outward_facts K.simple K.chord Φ.a
    have inj := turned_inj K.simple K.chord Φ.a
    have h0 : (Φ.a.outward η).run 0 ∈ N := by
      have : (Φ.a.outward η).run 0 = Φ.a.turn (pt 0) := by
        rw [← y0]; cases Φ.a
        · rfl
        · exact (N3_2.exchange_exchange _).symm
      rw [this]; exact N11_4Rfl.end_near _ _
    have ev : ∀ᶠ u in 𝓝[unitInterval] (0 : ℝ), (Φ.a.outward η).run u ∈ N :=
      (cr 0 ⟨le_rfl, zero_le_one⟩).eventually ((N11_4F.isOpen_near _ _).mem_nhds h0)
    have le : 𝓝[>] (0 : ℝ) ≤ 𝓝[unitInterval] (0 : ℝ) := nhdsWithin_le_iff.2 (Icc_mem_nhdsGT zero_lt_one)
    obtain ⟨u, hu', hu⟩ := ((ev.filter_mono le).and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
    have hm : (Φ.a.outward η).run u ∈ η.trace := by
      rw [← R11w.Rdm.outward_trace Φ.a]; exact ⟨u, ⟨hu.1.le, hu.2.le⟩, rfl⟩
    refine ⟨_, ?_, hu'⟩
    have ne0 : Φ.a.turn ((Φ.a.outward η).run u) ≠ pt 0 := fun k => hu.1.ne' (inj ⟨hu.1.le, hu.2.le⟩ unitInterval.zero_mem (k.trans y0.symm))
    have ne1 : Φ.a.turn ((Φ.a.outward η).run u) ≠ pole := fun k => hu.2.ne (inj ⟨hu.1.le, hu.2.le⟩ unitInterval.one_mem (k.trans y1.symm))
    rcases N9_3Fin.trace_split η hm with k | k | k
    · exact k
    · rw [k, K.chord.1] at ne0 ne1
      revert ne0 ne1
      cases Φ.a
      · exact fun h _ => absurd rfl h
      · exact fun _ h => absurd exch_zero h
    · rw [k, K.chord.2.1] at ne0 ne1
      revert ne0 ne1
      cases Φ.a
      · exact fun _ h => absurd rfl h
      · exact fun h _ => absurd exch_pole h
  have wc := flat ⟨image_mono Ioo_subset_Icc_self wη, wN⟩
  have wh : w ∉ half := N11_4F.physicalRay_compl_half _ wc
  have wend : w ≠ pt 0 ∧ w ≠ pole := by
    obtain ⟨u, hu, rfl⟩ := wη
    exact ⟨fun k => hu.1.ne' (K.simple ⟨hu.1.le, hu.2.le⟩ unitInterval.zero_mem (k.trans K.chord.1.symm)),
      fun k => hu.2.ne (K.simple ⟨hu.1.le, hu.2.le⟩ unitInterval.one_mem (k.trans K.chord.2.1.symm))⟩
  have wr : w ∈ Φ.s.physicalRay := by
    rcases N14_1.closure_physicalRay _ wc with k | ⟨r, hr, rfl⟩
    · exact absurd k wend.2
    · refine mem_image_of_mem _ (show 0 < Φ.s.sign * r from lt_of_le_of_ne (show 0 ≤ Φ.s.sign * r from hr) fun k => wend.1 ?_)
      have : r = 0 := (mul_eq_zero.1 k.symm).resolve_left (by cases Φ.s <;> norm_num [Side.sign])
      rw [this]; exact congrArg pt Complex.ofReal_zero
  have wx : w ∉ x.trace := fun k => (xb w k wh).elim wend.1 wend.2
  have wV : w ∈ closure V := by
    rw [← K.bank_wall] at wη
    obtain ⟨_, ⟨r, -, rfl⟩, e⟩ := wη
    have h1 := K.chart.2.image_closure (mem_image_of_mem φ (N7_3Fin.realPt_mem r))
    rw [K.chart.1.2.2.1.image_eq] at h1
    exact e ▸ h1
  obtain ⟨z₀, -, eV⟩ := K.comp
  have sV : V ⊆ half \ (η.trace ∪ x.trace) := eV ▸ connectedComponentIn_subset _ _
  have cV : IsPreconnected V := eV ▸ isPreconnected_connectedComponentIn
  constructor
  · rintro ⟨q, qV, qK⟩
    refine (sid_region cV K.sub cx hx.1.1.2.2 (disjoint_left.2 fun z hz k => (sV hz).2 (Or.inr k)) wr wx wV qV).along (kb_pre S) ?_ qK hp
    exact (kb_off S hx).union_right (disjoint_left.2 fun z hz k => bar_half _ k (kb_half S hz))
  · intro h
    refine ⟨p, sid_lane (N := N) K.comp cx (N4_1.isCompact_trace η).isClosed hT ?_ (N11_4F.isOpen_near _ _) ?_ ?_ hx.1.1.2.2 wr wx wV wN
      ⟨kb_half S hp, ?_⟩ h, hp⟩
    · rintro z ⟨h1, h2⟩ hz
      rcases N9_3Fin.trace_split x h2 with k | k | k
      · exact disjoint_left.1 K.apart h1 k
      · rw [k, hx.1.1.1] at hz; exact half_not_zero hz
      · rw [k, hx.1.1.2.1] at hz; exact half_not_pole hz
    · have := N11_4Avt.half_disc Φ.a (-(Φ.h Φ.a - 20 * Φ.L))
      rwa [neg_neg] at this
    · exact flat.trans (N11_4F.physicalRay_compl_half _)
    · have h1 : p ∈ Φ.J₀.e.near (Φ.J₀.deep Φ.D₀ + -(1 * Φ.J₀.L)) := (zoom_mem_near _ _ _ p).1 (kb_near S hp)
      rw [S.based.at_, deep_eq S, S.based.len] at h1
      exact N11_4Rdn.near_mono (by linarith) h1

end

end IGBlueprint.Lib.N11_4Sdp
