import IGBlueprint.Lib.N11_4SqbPln
import IGBlueprint.Lib.N11_4ScwFrt
import IGBlueprint.Lib.N11_4SqaSid

/-! # Node 11.4, shutting a gate: the lift of the long gate, and its crosscuts

`exists_lift_long`: a gate which is continuous on the long closed rectangle lifts there, also at the corners (proof as in `N11_4TfrLft`).
`Lg G`: the lift `G` in the half plane; `Cuts.lg`: every gate which is cut has one. `side_arc`: the chart of the side of a cross line `{re = x}` which touches `0`. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqa
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw
open IGBlueprint.Lib.N11_4Tfr (ret ret_mem ret_eq ret_left ret_cont ret_conn rect_conv)
open IGBlueprint.Lib.N14_1FinTrcFwd (real_closed real_not pole_not half_cases half_conn)
open IGBlueprint.Lib.N11_4Sqb (strip strip_sub strip_conn front_pt mid_strip)
open IGBlueprint.Lib.N9_3Fin (Cht)

local notation "I" => unitInterval

theorem long_closure : long ⊆ closure rect := by
  have h1 : closure withRails ⊆ closure rect := closure_minimal withRails_closure isClosed_closure
  refine Subset.trans (fun z hz => ?_) h1
  have h2 : ContinuousWithinAt (fun t : ℝ => (t : ℂ) + (z.im : ℂ) * Complex.I) (Ioo (-4) 4) z.re := by fun_prop
  have h3 : z.re ∈ closure (Ioo (-4 : ℝ) 4) := by rw [closure_Ioo (by norm_num)]; exact abs_le.1 hz.1
  have h4 := h2.mem_closure (t := withRails) h3 fun t ht => ⟨by simpa using abs_lt.2 ht, by simpa using hz.2⟩
  simpa using h4

theorem long_compact : IsCompact long := by
  have : long = Icc (-4 : ℝ) 4 ×ℂ Icc 0 1 := by
    ext z; exact and_congr_left fun _ => abs_le
  rw [this]; exact isCompact_Icc.reProdIm isCompact_Icc

section
variable {f : SphereMap} {R : Set Sph}

theorem lift_lim (hf : Extended f half R) (hR : R ⊆ half) {q : Gate} (qc : ContinuousOn q long) (hq : MapsTo q rect R)
    {w : ℂ} (hw : w ∈ long) : ∃ y, Tendsto (fun z => ret f (q z)) (𝓝[rect] w) (𝓝 y) := by
  set h : ℂ → Sph := fun z => ret f (q z) with hh
  have hc : ContinuousOn h rect := (ret_cont hf hR).comp (qc.mono rect_sub_long) hq
  have hm : ∀ z ∈ rect, h z ∈ half := fun z hz => ret_mem hf (hq hz)
  have : (𝓝[rect] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (long_closure hw)
  let C : {r : ℝ // 0 < r} → Set Sph := fun r => closure (h '' (Metric.ball w r ∩ rect))
  have : Nonempty {r : ℝ // 0 < r} := ⟨⟨1, one_pos⟩⟩
  have hC : ∀ r, C r ∈ map h (𝓝[rect] w) := fun r =>
    mem_of_superset (image_mem_map (inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds w r.2)) self_mem_nhdsWithin)) subset_closure
  have hK : IsPreconnected (⋂ r, C r) := by
    refine isPreconnected_iInter_directed C (fun r s => ⟨⟨min r.1 s.1, lt_min r.2 s.2⟩, ?_, ?_⟩) (fun _ => isClosed_closure) fun r => ?_
    · exact closure_mono (image_mono (inter_subset_inter_left _ (Metric.ball_subset_ball (min_le_left _ _))))
    · exact closure_mono (image_mono (inter_subset_inter_left _ (Metric.ball_subset_ball (min_le_right _ _))))
    · exact (((convex_ball w r).inter rect_conv).isPreconnected.image _ (hc.mono inter_subset_right)).closure
  have hcl : (⋂ r, C r) ⊆ closure half := fun v hv =>
    closure_mono (by rintro _ ⟨z, hz, rfl⟩; exact hm z hz.2) (mem_iInter.1 hv ⟨1, one_pos⟩)
  have hfib : ∀ v ∈ ⋂ r, C r, f v = q w := by
    intro v hv
    by_contra hne
    obtain ⟨A, B, hA, hB, h1, h2, h3⟩ := t2_separation hne
    obtain ⟨O, hO, hvO, hOs⟩ := mem_nhdsWithin.1 (hf.2 v (hcl hv) (hA.mem_nhds h1))
    obtain ⟨r, hr, hrs⟩ := Metric.mem_nhdsWithin_iff.1 (qc w hw (hB.mem_nhds h2))
    obtain ⟨_, h4, z, hz, rfl⟩ := mem_closure_iff.1 (mem_iInter.1 hv ⟨r, hr⟩) O hO hvO
    have h5 : f (h z) ∈ A := hOs ⟨h4, subset_closure (hm z hz.2)⟩
    have h6 : q z ∈ B := hrs ⟨hz.1, rect_sub_long hz.2⟩
    rw [show f (h z) = q z from ret_eq hf (hq hz.2)] at h5
    exact disjoint_left.1 h3 h5 h6
  have hsub := fibre_subsingleton hf hR hK hcl hfib
  have hcp : ∀ x, ClusterPt x (map h (𝓝[rect] w)) → x ∈ ⋂ r, C r := fun x hx =>
    mem_iInter.2 fun r => by
      have := hx.mono (le_principal_iff.2 (hC r))
      rwa [← mem_closure_iff_clusterPt, isClosed_closure.closure_eq] at this
  obtain ⟨y, hy⟩ := exists_clusterPt_of_compactSpace (map h (𝓝[rect] w))
  exact ⟨y, le_nhds_of_unique_clusterPt fun x hx => hsub (hcp x hx) (hcp y hy)⟩

/-- **A long gate lifts, with its rails, its ends and its corners.** -/
theorem exists_lift_long (hf : Extended f half R) (hR : R ⊆ half) {q : Gate} (qc : ContinuousOn q long) (hq : MapsTo q rect R) :
    ∃ G : Gate, ContinuousOn G long ∧ MapsTo G rect half ∧ MapsTo G long (closure half) ∧ EqOn (f ∘ G) q long := by
  have hc : ContinuousOn (fun z => ret f (q z)) rect := (ret_cont hf hR).comp (qc.mono rect_sub_long) hq
  have hm : ∀ z ∈ rect, ret f (q z) ∈ half := fun z hz => ret_mem hf (hq hz)
  have lim := fun w (hw : w ∈ long) => lift_lim hf hR qc hq hw
  set G : Gate := extendFrom rect fun z => ret f (q z) with hG
  have gc : ContinuousOn G long := continuousOn_extendFrom long_closure lim
  have ge : ∀ z ∈ rect, G z = ret f (q z) := fun z hz => extendFrom_eq (subset_closure hz) (hc z hz)
  have gm : MapsTo G rect half := fun z hz => by rw [ge z hz]; exact hm z hz
  have gcl : MapsTo G long (closure half) := fun z hz =>
    ((gc z hz).mono rect_sub_long).mem_closure (long_closure hz) gm
  refine ⟨G, gc, gm, gcl, ?_⟩
  refine EqOn.of_subset_closure (s := rect) (fun z hz => ?_) (hf.2.comp gc gcl) qc rect_sub_long long_closure
  show f (G z) = q z
  rw [ge z hz]; exact ret_eq hf (hq hz)
end

/-! ### The lift -/

/-- The gate in the half plane. -/
structure Lg (G : Gate) : Prop where
  cont : ContinuousOn G long
  inj : InjOn G long
  up : ∀ z ∈ strip, G z ∈ half
  line : ∀ z ∈ long, (z.im = 0 ∨ z.im = 1) → ∃ v : ℝ, v ≠ 0 ∧ G z = realPt v

variable {far : Bool} {δ : ℝ} {d : ChordData} {g : ℂ → Sph} {G : Gate}

/-- A point of the line does not go into the region. -/
theorem half_of_region (hd : d.good) {p : Sph} (hp : p ∈ closure half) (h : d.f p ∈ d.region) : p ∈ half := by
  obtain ⟨u, hu, e⟩ := h
  by_contra hn
  have hno : pole ∉ d.region := fun h => pole_not (hd.2.2 h)
  have hm : d.f u ∈ d.region := ⟨u, hu, rfl⟩
  have hne : u ≠ p := fun h => hn (h ▸ hu)
  obtain ⟨A, B, hA, hB, h1, h2, h3⟩ := t2_separation hne
  have o1 : IsOpen (d.f '' (half ∩ A)) := N11_4Tfr.chart_open hd.2.1 hd.2.2 inter_subset_left (N17_2Far.isOpen_half.inter hA)
  have h4 : d.f p ∈ d.f '' (half ∩ A) := by rw [← e]; exact ⟨u, ⟨hu, h1⟩, rfl⟩
  obtain ⟨O, hO, hpO, hOs⟩ := mem_nhdsWithin.1 (hd.2.1.2 p hp (o1.mem_nhds h4))
  obtain ⟨z, ⟨hzO, hzB⟩, hz⟩ := mem_closure_iff.1 hp (O ∩ B) (hO.inter hB) ⟨hpO, h2⟩
  obtain ⟨z', hz', e'⟩ := hOs ⟨hzO, subset_closure hz⟩
  have := hd.2.1.1.2.2.1.injOn hz'.1 hz e'
  exact disjoint_left.1 h3 (this ▸ hz'.2) hzB

theorem exists_lg (hd : d.good) (hc : Cuts far δ d g) : ∃ G, Lg G ∧ EqOn (d.f ∘ G) g long ∧ LiftOf d g G := by
  obtain ⟨G, gc, gm, gcl, ge⟩ := exists_lift_long hd.2.1 hd.2.2 hc.cont fun z hz => hc.inside z (rect_sub_long hz) hz.2
  have e : ∀ z ∈ long, d.f (G z) = g z := ge
  refine ⟨G, ⟨gc, fun x hx y hy h => hc.inj hx hy (by rw [← e x hx, ← e y hy, h]), fun z hz => ?_, fun z hz hi => ?_⟩, ge,
    ⟨gc.mono withRails_sub_long, gm, ge.mono withRails_sub_long⟩⟩
  · exact half_of_region hd (gcl (strip_sub hz)) (by rw [e z (strip_sub hz)]; exact hc.inside z (strip_sub hz) hz.2)
  · rcases half_cases (gcl hz) with h | h | ⟨v, h⟩
    · exact absurd (mem_image_of_mem d.f h) (by rw [e z hz]; exact hc.rails z hz hi)
    · exact absurd ⟨z, hz, by rw [← e z hz, h]; rfl⟩ hc.goal
    · refine ⟨v, ?_, h⟩
      rintro rfl
      exact hc.launch ⟨z, hz, by rw [← e z hz, h, N14_1FinTrcLst.real_zero]; rfl⟩

/-! ### The cross lines -/

def arc (x : ℝ) : Set ℂ := {z | z.re = x ∧ z.im ∈ Icc 0 1}

theorem arc_zero : arc 0 = transverse := by
  ext z
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨by rw [h1]; norm_num, h2⟩, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1.2⟩

theorem arc_long {x : ℝ} (hx : |x| ≤ 4) : arc x ⊆ long := fun z hz => ⟨by rw [hz.1]; exact hx, hz.2⟩

theorem ver_cont (x : ℝ) : Continuous fun t : ℝ => (⟨x, t⟩ : ℂ) := by
  have : (fun t : ℝ => (⟨x, t⟩ : ℂ)) = fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I := by funext t; apply Complex.ext <;> simp
  rw [this]; fun_prop

theorem hor_cont (c : ℝ) : Continuous fun t : ℝ => (⟨t, c⟩ : ℂ) := by
  have : (fun t : ℝ => (⟨t, c⟩ : ℂ)) = fun t : ℝ => (t : ℂ) + (c : ℂ) * Complex.I := by funext t; apply Complex.ext <;> simp
  rw [this]; fun_prop

/-- **The chart of the side of a cross line** which touches `0`. -/
theorem side_arc {x a b : ℝ} (cont : ContinuousOn G (arc x)) (inj : InjOn G (arc x)) (up : ∀ t ∈ Ioo (0 : ℝ) 1, G ⟨x, t⟩ ∈ half)
    (ha : G ⟨x, 0⟩ = realPt a) (hb : G ⟨x, 1⟩ = realPt b) (hF : far = false → 0 < a * b) (hT : far = true → a * b < 0) :
    ∃ ψ S h, Sd far (G '' arc x) (G ⟨x, 1/2⟩) ψ S h := by
  have fin : ∀ t ∈ I, G ⟨x, t⟩ ≠ pole := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, ha]; exact OnePoint.coe_ne_infty _
    rcases ht.2.eq_or_lt with h' | h'
    · rw [h', hb]; exact OnePoint.coe_ne_infty _
    · exact fun e => pole_not (e ▸ up t ⟨h, h'⟩)
  have mem : ∀ t ∈ I, (⟨x, t⟩ : ℂ) ∈ arc x := fun t ht => ⟨rfl, ht⟩
  set κ : ℝ → ℂ := fun t => value (G ⟨x, t⟩) with hκ
  have e : ∀ t ∈ I, pt (κ t) = G ⟨x, t⟩ := fun t ht => N17_2Chart.pt_value (fin t ht)
  have hl : ContinuousOn (fun t : ℝ => (⟨x, t⟩ : ℂ)) I := (ver_cont x).continuousOn
  have cr : Cr κ a b := by
    refine ⟨(N10_8Fin.Wc.value_cont (K := {p | p ≠ pole}) (fun h => h rfl)).comp (cont.comp hl mem) fin, fun s hs t ht h => ?_, ?_, ?_, fun t ht => ?_⟩
    · have h1 := inj (mem s hs) (mem t ht) (by rw [← e s hs, ← e t ht, h])
      exact congrArg Complex.im h1
    · show value (G ⟨x, 0⟩) = a
      rw [ha]; rfl
    · show value (G ⟨x, 1⟩) = b
      rw [hb]; rfl
    · have h1 := up t ht
      rw [← e t ⟨ht.1.le, ht.2.le⟩] at h1
      exact N17_2Chart.mem_half.1 h1
  have him : pt '' (κ '' I) = G '' arc x := by
    ext p
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨_, mem t ht, (e t ht).symm⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨_, ⟨z.im, hz.2, rfl⟩, ?_⟩
      rw [e z.im hz.2]
      exact congrArg G (Complex.ext hz.1.symm rfl)
  obtain ⟨ψ, S, h, H⟩ := exists_side (far := far) cr hF hT (t₀ := 1/2) (by norm_num)
  rw [him, e (1/2) (by constructor <;> norm_num)] at H
  exact ⟨ψ, S, h, H⟩

/-- The two ends of a rail lie on one side of `0`. -/
theorem Lg.sign (L : Lg G) {c x x' v v' : ℝ} (hc : c = 0 ∨ c = 1) (hx : |x| ≤ 4) (hx' : |x'| ≤ 4) (hv : G ⟨x, c⟩ = realPt v) (hv' : G ⟨x', c⟩ = realPt v') :
    0 < v * v' := by
  have mem : ∀ t ∈ Icc (-4 : ℝ) 4, (⟨t, c⟩ : ℂ) ∈ long := fun t ht => ⟨abs_le.2 ht, by rcases hc with rfl | rfl <;> simp⟩
  have hl : ContinuousOn (fun t : ℝ => (⟨t, c⟩ : ℂ)) (Icc (-4) 4) := (hor_cont c).continuousOn
  have hr : ∀ t ∈ Icc (-4 : ℝ) 4, ∃ v : ℝ, v ≠ 0 ∧ G ⟨t, c⟩ = realPt v := fun t ht => L.line _ (mem t ht) hc
  set u : ℝ → ℝ := fun t => (value (G ⟨t, c⟩)).re with hu
  have uc : ContinuousOn u (Icc (-4) 4) := Complex.continuous_re.comp_continuousOn
    ((N10_8Fin.Wc.value_cont (K := {p | p ≠ pole}) (fun h => h rfl)).comp (L.cont.comp hl mem) fun t ht => by
      obtain ⟨w, -, e⟩ := hr t ht
      show G ⟨t, c⟩ ≠ pole
      rw [e]; exact OnePoint.coe_ne_infty _)
  have ue : ∀ t (w : ℝ), G ⟨t, c⟩ = realPt w → u t = w := fun t w e => by simp only [hu, e]; rfl
  have u0 : (0 : ℝ) ∉ u '' Icc (-4) 4 := by
    rintro ⟨t, ht, e⟩
    obtain ⟨w, h0, e'⟩ := hr t ht
    exact h0 ((ue t w e').symm.trans e)
  have key : ∀ s ∈ Icc (-4 : ℝ) 4, ∀ t ∈ Icc (-4 : ℝ) 4, u s < 0 → ¬ 0 < u t := fun s hs t ht k k' =>
    u0 (isPreconnected_Icc.intermediate_value hs ht uc ⟨k.le, k'.le⟩)
  have m1 := abs_le.1 hx
  have m2 := abs_le.1 hx'
  have n1 : u x ≠ 0 := fun e => u0 ⟨x, m1, e⟩
  have n2 : u x' ≠ 0 := fun e => u0 ⟨x', m2, e⟩
  rw [← ue x v hv, ← ue x' v' hv']
  rcases lt_or_gt_of_ne n1 with k | k <;> rcases lt_or_gt_of_ne n2 with k' | k'
  · exact mul_pos_of_neg_of_neg k k'
  · exact absurd k' (key x m1 x' m2 k)
  · exact absurd k (key x' m2 x m1 k')
  · exact mul_pos k k'

/-- The sign of a visible point is kept. -/
theorem Sd.sign {K : Set Sph} {c : Sph} {ψ : SphereMap} {S : Set ℝ} {h : ℝ → ℝ} (H : Sd far K c ψ S h) {x y : ℝ} (e : ψ (realPt x) = realPt y) (hy : y ≠ 0) :
    0 < x * y := by
  obtain ⟨h1, h2⟩ := H.inv x y e
  have hx : x ≠ 0 := by
    rintro rfl
    rw [N14_1FinTrcLst.real_zero, H.zero, ← N14_1FinTrcLst.real_zero] at e
    exact hy (N14_1FinTrcLst.real_inj e).symm
  rcases lt_or_gt_of_ne hy with k | k
  · have h3 := H.mono h1 H.org k.le
    rw [H.hzero, h2] at h3
    exact mul_pos_of_neg_of_neg (lt_of_le_of_ne h3 hx) k
  · have h3 := H.mono H.org h1 k.le
    rw [H.hzero, h2] at h3
    exact mul_pos (lt_of_le_of_ne h3 (Ne.symm hx)) k

end IGBlueprint.Lib.N11_4Sqa
