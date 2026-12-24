import IGBlueprint.Lib.N11_4TgeTwo
import IGBlueprint.Lib.N11_4TgeCov

/-! # Node 11.4, `HullStep`: the two sets of a key, and the pairs

A key is a crossing `a` (frame of the box) and the cut arcs `b t` of the shields (base coordinates). `RR J p`: the hull and what the arcs of `p` have before a visit of it; `TT J z c v p`:
the far levels, from the tip to the far arc, and what may follow the arcs. `keys J`: compact. `pairs`: finitely many pairs and a Borel index. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tge
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rfl
open IGBlueprint.Lib.N11_4Tga (farC)
open IGBlueprint.Lib.N11_4R (Crosses)
open IGBlueprint.Lib.N11_4Sqg (inner outer Pair)
open IGBlueprint.Lib.N11_4Tfa (farPt endPt)

attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

local notation "I" => unitInterval

variable {J : Junction}

local instance : Finite Side := side_finite
local instance : Fintype Side := Fintype.ofFinite Side

abbrev Ky : Type := Curve × (Side → Curve)

def EB (J : Junction) (t : Side) (b : Curve) : Set Sph := {q | Act J t ∧ q ∈ early (Hu J) b}
def LB (J : Junction) (t : Side) (b : Curve) : Set Sph := {q | Act J t ∧ q ∈ late (KR J t) univ b}

def RR (J : Junction) (p : Ky) : Set Sph := Hu J ∪ early (Hu J) (ca J p.1) ∪ (EB J .left (p.2 .left) ∪ EB J .right (p.2 .right))
def TT (J : Junction) (z : ℂ) (c : Curve) (v : ℝ) (p : Ky) : Set Sph :=
  farC J ∪ dl J.e (J.a * J.L) '' midFar J z c v p.1 ∪ (LB J .left (p.2 .left) ∪ LB J .right (p.2 .right))

/-- The value for a side without label. -/
def cst : Curve := Curve.ofFun fun _ => pt 0

open Classical in
def bset (J : Junction) (t : Side) : Set Curve := if Act J t then KH J t else {cst}

def keys (J : Junction) : Set Ky := (J.mid J.i).K ×ˢ univ.pi (bset J)

theorem bset_act {t : Side} (h : Act J t) : bset J t = KH J t := ite_eq_left h
theorem bset_not {t : Side} (h : ¬ Act J t) : bset J t = {cst} := ite_eq_right h

theorem keys_b {p : Ky} (hp : p ∈ keys J) {t : Side} (h : Act J t) : p.2 t ∈ KH J t := bset_act h ▸ hp.2 t (mem_univ _)

theorem keys_compact (hJ : J.OK) : IsCompact (keys J) := by
  refine (N11_4Ar.isCompact_of_compactCurves (hJ.models.midBox J.i).valid.2.2.2.2.2.2.1).prod (isCompact_univ_pi fun t => ?_)
  by_cases h : Act J t
  · rw [bset_act h]; exact kh_compact hJ h
  · rw [bset_not h]; exact isCompact_singleton

theorem usc_image {X : Type} [TopologicalSpace X] {K : Set X} {R : X → Set Sph} (hR : Usc K R) {f : Sph → Sph} (hf : Continuous f) : Usc K fun a => f '' R a := by
  intro a a₀ p ha h₀ hl hp
  choose p' hp' e using hp
  obtain ⟨k, hk, q, hq, h⟩ := hR a a₀ p' ha h₀ hl hp'
  exact ⟨k, hk, f q, mem_image_of_mem _ hq, by simpa only [Function.comp_def, e] using (hf.tendsto q).comp h⟩

theorem usc_eb (hJ : J.OK) (t : Side) : Usc (keys J) fun p => EB J t (p.2 t) := by
  by_cases h : Act J t
  · have e : (fun p : Ky => EB J t (p.2 t)) = fun p => early (Hu J) (p.2 t) := funext fun p => ext fun q => ⟨fun k => k.2, fun k => ⟨h, k⟩⟩
    rw [e]
    exact usc_comp (early_usc (K := KH J t) (fun b hb => kh_simple hJ h hb) (hu_closed J)) (f := fun p : Ky => p.2 t) (by fun_prop) fun p hp => keys_b hp h
  · have e : (fun p : Ky => EB J t (p.2 t)) = fun _ => ∅ := funext fun p => eq_empty_of_forall_notMem fun q k => h k.1
    rw [e]; exact usc_empty

theorem usc_lb (hJ : J.OK) (t : Side) : Usc (keys J) fun p => LB J t (p.2 t) := by
  by_cases h : Act J t
  · have e : (fun p : Ky => LB J t (p.2 t)) = fun p => late (KR J t) univ (p.2 t) := funext fun p => ext fun q => ⟨fun k => k.2, fun k => ⟨h, k⟩⟩
    rw [e]
    exact usc_comp (late_usc (K' := univ) (kr_compact hJ h) (fun c hc => (kr_mem hJ h c hc).1) isClosed_univ) (f := fun p : Ky => p.2 t) (by fun_prop) fun p _ => mem_univ _
  · have e : (fun p : Ky => LB J t (p.2 t)) = fun _ => ∅ := funext fun p => eq_empty_of_forall_notMem fun q k => h k.1
    rw [e]; exact usc_empty

theorem ca_simple (hJ : J.OK) {a : Curve} (ha : a ∈ (J.mid J.i).K) : (ca J a).Simple := N6_5.simple_map_dilation (mid_cross hJ ha).1 (Real.exp_pos _)

theorem ca_cont (J : Junction) : Continuous (ca J) := N17_2Chart.continuous_mapCurve (dl_cont _ _)

theorem rr_usc (hJ : J.OK) : Usc (keys J) (RR J) := by
  refine usc_union (usc_union (usc_const (hu_closed J)) ?_) (usc_union (usc_eb hJ _) (usc_eb hJ _))
  exact usc_comp (early_usc (K := ca J '' (J.mid J.i).K) (by rintro _ ⟨a, ha, rfl⟩; exact ca_simple hJ ha) (hu_closed J)) (f := fun p : Ky => ca J p.1)
    ((ca_cont J).comp continuous_fst) fun p hp => mem_image_of_mem _ hp.1

variable {z : ℂ} {c : Curve} {v : ℝ}

theorem outer_open (F : BoxData) : IsOpen (outer F) := isOpen_interior

theorem tt_usc (hJ : J.OK) (H : FarPt J z c v) : Usc (keys J) (TT J z c v) := by
  refine usc_union (usc_union (usc_const (N11_4Sra.cap_closed _ _)) (usc_image ?_ (dl_cont _ _))) (usc_union (usc_lb hJ _) (usc_lb hJ _))
  refine usc_union (usc_union (usc_comp (lnk_usc (K := univ) (mid_valid hJ) H.line H.mid) (f := fun p : Ky => p.1) continuous_fst fun _ _ => mem_univ _)
    (usc_const (fol_closed c H.time))) ?_
  exact usc_comp (late_usc (K' := univ) (hJ.central.midCompact J.i).1 (fun d hd => ((hJ.central.midCompact J.i).2 d hd).1) (outer_open _).isClosed_compl)
    (f := fun p : Ky => p.1) continuous_fst fun _ _ => mem_univ _

/-! ### The clauses at one key -/

/-- What some key gives. -/
structure Some' (J : Junction) : Prop where
  far : J.FarArc .redraw
  edge : ∀ t, Act J t → (J.edgeK J.h t).Nonempty
  conn : IsPreconnected (Hu J)

theorem Some'.mid (S : Some' J) : (J.midK J.i).Nonempty := by
  obtain ⟨c, hc, -⟩ := S.far; exact ⟨c, hc⟩

theorem end_hu (J : Junction) : endPt J ∈ Hu J := subset_closure (Or.inl (Or.inl (Or.inl ⟨N11_4Tfa.end_cl _, end_near _ _⟩)))

theorem far_mem (J : Junction) : farPt J ∈ farC J := N11_4Sra.other_cap _ _

theorem rr_conn (S : Some' J) (p : Ky) : IsPreconnected (RR J p) := by
  have h1 := early_conn S.conn (ca J p.1)
  have h2 : ∀ t b, IsPreconnected (Hu J ∪ EB J t b) := fun t b => by
    by_cases h : Act J t
    · have e : EB J t b = early (Hu J) b := ext fun q => ⟨fun k => k.2, fun k => ⟨h, k⟩⟩
      rw [e]; exact early_conn S.conn b
    · have e : EB J t b = ∅ := eq_empty_of_forall_notMem fun q k => h k.1
      rw [e, union_empty]; exact S.conn
  have h3 := (h1.union (endPt J) (Or.inl (end_hu J)) (Or.inl (end_hu J)) (h2 .left (p.2 .left))).union (endPt J) (Or.inl (Or.inl (end_hu J))) (Or.inl (end_hu J)) (h2 .right (p.2 .right))
  convert h3 using 1
  unfold RR; ext q; simp only [mem_union]; tauto

theorem mid_conn (hJ : J.OK) (H : FarPt J z c v) {a : Curve} (ha : a ∈ (J.mid J.i).K) : IsPreconnected (midFar J z c v a) := by
  have hB := mid_valid hJ
  have hc := mid_cross hJ ha
  have h1 : IsPreconnected (lnk (J.mid J.i) z a ∪ fol c v) := (lnk_conn hB H.line H.mid).union _ (end_lnk hB hc) (H.eq ▸ mem_image_of_mem _ ⟨le_rfl, H.time.2⟩)
    (N11_4Sra.run_conn c H.time.1 le_rfl)
  have ht := tip_lnk (z := z) hB hc
  refine isPreconnected_of_forall a.finish fun q hq => ?_
  rcases hq with hq | ⟨d, hd, s, hs, u, hu, hsu, e, ho, rfl⟩
  · exact ⟨_, subset_union_left, Or.inl ht, hq, h1⟩
  · refine ⟨d.run '' Icc s 1, ?_, ?_, mem_image_of_mem _ ⟨hsu, hu.2⟩, N11_4Sra.run_conn d hs.1 le_rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact Or.inr ⟨d, hd, s, hs, x, ⟨hs.1.trans hx.1, hx.2⟩, hx.1, e, ho, rfl⟩
    · refine ⟨s, ⟨le_rfl, hs.2⟩, ?_⟩
      rw [← e, N47_3Fin.run_part_one]

/-- The far arc ends in the far levels. -/
theorem fol_far (hJ : J.OK) (H : FarPt J z c v) : dl J.e (J.a * J.L) c.finish ∈ farC J := by
  have hL := hJ.pos
  obtain ⟨a0, a1⟩ := aa_mem hJ
  refine ⟨dl_cl.2 (subset_closure (((hJ.central.midCompact J.i).2 c H.mem).2.1 (mem_image_of_mem _ ⟨zero_le_one, le_rfl⟩))), fun k => H.far ?_⟩
  exact N11_4Rdn.near_mono (by linarith) (dl_near.1 k)

theorem lb_conn (hJ : J.OK) {t : Side} {b : Curve} (hb : Act J t → b ∈ KH J t) : IsPreconnected (farC J ∪ LB J t b) := by
  have hL := hJ.pos
  obtain ⟨m0, m1⟩ := mm_mem hJ
  refine isPreconnected_of_forall (farPt J) fun q hq => ?_
  rcases hq with hq | ⟨h, d, hd, s, hs, u, hu, hsu, e, -, rfl⟩
  · exact ⟨_, subset_union_left, far_mem J, hq, N11_4Sra.cap_conn _ _⟩
  · have hK := kr_mem hJ h d hd
    have h1 : d.run s ∈ farC J := by
      refine ⟨hK.2 (mem_image_of_mem _ hs), fun k => (kh_mem hJ h (hb h)).2.1 ?_⟩
      rw [← e, N47_3Fin.run_part_one]
      exact N11_4Rdn.near_mono (by linarith) k
    refine ⟨farC J ∪ d.run '' Icc s 1, union_subset_union_right _ ?_, Or.inl (far_mem J), Or.inr (mem_image_of_mem _ ⟨hsu, hu.2⟩),
      (N11_4Sra.cap_conn _ _).union _ h1 (mem_image_of_mem _ ⟨le_rfl, hs.2⟩) (N11_4Sra.run_conn d hs.1 le_rfl)⟩
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨h, d, hd, s, hs, x, ⟨hs.1.trans hx.1, hx.2⟩, hx.1, e, subset_univ _, rfl⟩

theorem tt_conn (hJ : J.OK) (H : FarPt J z c v) {p : Ky} (hp : p ∈ keys J) : IsPreconnected (TT J z c v p) := by
  have h1 : IsPreconnected (farC J ∪ dl J.e (J.a * J.L) '' midFar J z c v p.1) :=
    (N11_4Sra.cap_conn _ _).union _ (fol_far hJ H) (mem_image_of_mem _ (Or.inl (Or.inr (mem_image_of_mem _ ⟨H.time.2, le_rfl⟩)))) ((mid_conn hJ H hp.1).image _ (dl_cont _ _).continuousOn)
  have h2 : ∀ t, IsPreconnected (farC J ∪ LB J t (p.2 t)) := fun t => lb_conn hJ fun h => keys_b hp h
  have h3 := (h1.union (farPt J) (Or.inl (far_mem J)) (Or.inl (far_mem J)) (h2 .left)).union (farPt J) (Or.inl (Or.inl (far_mem J))) (Or.inl (far_mem J)) (h2 .right)
  convert h3 using 1
  unfold TT; ext q; simp only [mem_union]; tauto

theorem hu_half (hJ : J.OK) : Hu J ⊆ closure half := fun _ h => (back_cup hJ h).1

theorem rr_half (hJ : J.OK) {p : Ky} (hp : p ∈ keys J) : RR J p ⊆ closure half := by
  have hb : ∀ t, EB J t (p.2 t) ⊆ closure half := fun t q hq => (kh_mem hJ hq.1 (keys_b hp hq.1)).1 (early_sub _ _ hq.2)
  refine union_subset (union_subset (hu_half hJ) fun q hq => ?_) (union_subset (hb _) (hb _))
  have h1 := (mid_valid hJ).2.2 (cross_area (mid_cross hJ hp.1) (ca_trace.1 (early_sub _ _ hq)))
  exact subset_closure (dl_half.1 h1)

theorem tt_half (hJ : J.OK) (H : FarPt J z c v) {p : Ky} (hp : p ∈ keys J) : TT J z c v p ⊆ closure half := by
  have hb : ∀ t, LB J t (p.2 t) ⊆ closure half := fun t q hq => by
    obtain ⟨h, d, hd, -, -, u, hu, -, -, -, rfl⟩ := hq
    exact (kr_mem hJ h d hd).2 (mem_image_of_mem _ hu)
  refine union_subset (union_subset (fun _ h => h.1) ?_) (union_subset (hb _) (hb _))
  rintro _ ⟨q, hq, rfl⟩
  exact dl_cl.2 (subset_closure (tgt_half hJ (mid_tgt hJ H hp.1 hq)))

/-- **What was before is off what may follow.** -/
theorem rr_tt (hJ : J.OK) (S : Some' J) (H : FarPt J z c v) {p : Ky} (hp : p ∈ keys J) : Disjoint (RR J p) (TT J z c v p) := by
  have hM := S.mid
  have hE := S.edge
  have hL := hJ.pos
  rw [disjoint_left]
  have hb : ∀ t, ∀ q ∈ EB J t (p.2 t), q ∈ TT J z c v p → False := by
    rintro t q ⟨h, hq⟩ k
    have hk := keys_b hp h
    have key : ∀ t', q ∈ LB J t' (p.2 t') → False := by
      rintro t' ⟨h', hq'⟩
      by_cases e : t = t'
      · subst e; exact eb_lb hJ h hk hq hq'
      · exact eb_other hJ hM hE e h h' hk hq hq'
    rcases k with (k | k) | (k | k)
    · exact eb_far hJ hM hE h hk hq k
    · exact eb_tgt hJ hM hE h hk hq (mid_tgt hJ H hp.1 (mem_bf.1 k))
    · exact key _ k
    · exact key _ k
  rintro q ((h | h) | (h | h)) k
  · have key : ∀ t', q ∈ LB J t' (p.2 t') → False := fun t' ⟨h', hq'⟩ => hu_lb hJ hM hE h' (keys_b hp h') h hq'
    rcases k with (k | k) | (k | k)
    · exact hu_far hJ h k
    · exact hu_tgt hJ hE h (mid_tgt hJ H hp.1 (mem_bf.1 k))
    · exact key _ k
    · exact key _ k
  · have key : ∀ t', q ∈ LB J t' (p.2 t') → False := by
      rintro t' ⟨h', hq'⟩
      obtain ⟨y, hy, x, hx, rfl, -⟩ := lb_off hJ h' (keys_b hp h') hq'
      exact ca_edge hJ hM h' hp.1 hy hx (early_sub _ _ h)
    rcases k with (k | k) | (k | k)
    · exact ca_far hJ hp.1 (early_sub _ _ h) k
    · exact ea_mid hJ hE H hp.1 h (mem_bf.1 k)
    · exact key _ k
    · exact key _ k
  · exact hb _ q h k
  · exact hb _ q h k

/-- **The pairs.** -/
theorem pairs (hJ : J.OK) (S : Some' J) (H : FarPt J z c v) (hne : (keys J).Nonempty) :
    ∃ (n : ℕ) (N C : Fin n → Set Sph) (ix : Ky → Fin n), Measurable ix ∧ (∀ i, Pair (N i) (C i) ∧ Hu J ⊆ N i ∧ farC J ⊆ C i) ∧
      ∀ p ∈ keys J, RR J p ⊆ N (ix p) ∧ TT J z c v p ⊆ C (ix p) := by
  obtain ⟨n, N, C, ix, h1, h2, h3⟩ := cover (keys_compact hJ) hne (rr_usc hJ) (tt_usc hJ H) (fun p _ => rr_conn S p) (fun p hp => tt_conn hJ H hp) (fun p hp => rr_half hJ hp)
    (fun p hp => tt_half hJ H hp) (fun p hp => rr_tt hJ S H hp) (fun p _ => ⟨_, Or.inl (Or.inl (end_hu J)), N11_4Sra.end_off _⟩) fun p _ => ⟨_, Or.inl (Or.inl (far_mem J)), N11_4Sra.other_off _⟩
  refine ⟨n, N, C, ix, h1, fun i => ?_, h3⟩
  obtain ⟨k, p, -, k1, k2⟩ := h2 i
  exact ⟨k, fun q hq => k1 (Or.inl (Or.inl hq)), fun q hq => k2 (Or.inl (Or.inl hq))⟩

open Classical in
/-- From the trimmed record to a key. -/
def nrm (J : Junction) (s : Ky) : Ky := (s.1, fun t => if Act J t then s.2 t else cst)

theorem nrm_meas (J : Junction) : Measurable (nrm J) := by
  refine measurable_fst.prodMk (measurable_pi_iff.2 fun t => ?_)
  by_cases h : Act J t
  · have e : (fun s => (nrm J s).2 t) = fun s : Ky => s.2 t := funext fun s => ite_eq_left h
    exact (congrArg Measurable e).mpr ((measurable_pi_apply t).comp measurable_snd)
  · have e : (fun s => (nrm J s).2 t) = fun _ : Ky => cst := funext fun s => ite_eq_right h
    exact (congrArg Measurable e).mpr measurable_const

theorem nrm_mem {s : Ky} (h1 : s.1 ∈ (J.mid J.i).K) (h2 : ∀ t, Act J t → s.2 t ∈ KH J t) : nrm J s ∈ keys J := by
  refine ⟨h1, fun t _ => ?_⟩
  by_cases h : Act J t
  · rw [bset_act h, show (nrm J s).2 t = s.2 t from ite_eq_left h]; exact h2 t h
  · rw [bset_not h, show (nrm J s).2 t = cst from ite_eq_right h]; rfl

end IGBlueprint.Lib.N11_4Tge
