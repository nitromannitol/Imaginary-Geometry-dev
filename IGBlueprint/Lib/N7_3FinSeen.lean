import IGBlueprint.Lib.N7_3FinPiece

/-!
# Node 7.3: the wall read along a walk

`seen s u f y` is the wall value at the real point `y` of a chart `f`: the value of `u` where the
chart follows the original side `s`, and zero elsewhere. `Hgt k s u f b`: the boundary values `b`
are those of the read wall, off finitely many points. `Hgt.comp` and `Hgt.aff` transport this
through a piece of the walk and through an affine map.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint
open N17_2Chart (aff)

def near (s : Side) (f : SphereMap) (y : ℝ) : Prop :=
  ∀ᶠ x in 𝓝 y, f (realPt x) ∈ s.physicalRay

def seen (s : Side) (u : Wall) (f : SphereMap) (y : ℝ) : ℝ :=
  if near s f y then u.val |(value (f (realPt y))).re| else 0

def Hgt (k : ℝ) (s : Side) (u : Wall) (f : SphereMap) (b : ℝ → ℝ) : Prop :=
  ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S,
    (f (realPt y) ∈ s.opp.physicalRay → b y = -(s.sign * lam k * (1 + avoid k))) ∧
    (f (realPt y) ∉ s.opp.physicalRay → b y = s.sign * lam k * (seen s u f y - 1)) ∧
    (s.sign * y < 0 → f (realPt y) ∉ s.opp.physicalRay → seen s u f y ≤ 0)

/-- The chart of one piece `c` of a walk. -/
structure Piece (s : Side) (ζ : SphereMap) (c : Curve) : Prop where
  emb : Emb ζ
  walk : Walk s c
  left : ∀ y : ℝ, s.sign * y ≤ 0 → ζ (realPt y) ∈ s.opp.physicalRay ∪ c.trace
  right : (∀ y : ℝ, 0 < s.sign * y → ζ (realPt y) ∈ c.trace) ∨
    ∀ y : ℝ, 0 < s.sign * y → ∃ z : ℝ, ζ (realPt y) = realPt z ∧ realPt z ∉ c.trace

theorem Trav.piece {s : Side} {ζ : SphereMap} {c : Curve} (h : Trav s ζ c) : Piece s ζ c where
  emb := h.emb
  walk := h.walk
  left := fun y hy => by rw [← h.left]; exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  right := Or.inr fun y hy => by
    obtain ⟨g, hg, -⟩ := h.real
    refine ⟨g y, hg y hy.le, fun hm => ?_⟩
    rw [← hg y hy.le] at hm
    obtain ⟨x, hx, e⟩ := h.of_trace (realPt_mem y) hm
    rw [realPt_inj e] at hx
    exact absurd hy (not_lt.2 hx)

theorem Last.piece {s : Side} {ζ : SphereMap} {c : Curve} (h : Last s ζ c) : Piece s ζ c where
  emb := h.emb
  walk := h.walk
  left := fun y hy => by
    have h1 : ζ (realPt y) ∈ shut s := by rw [← h.left]; exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [shut_eq] at h1
    rcases h1 with h1 | h1
    · exact Or.inr (by rw [h1, ← h.walk.start]; exact start_mem c)
    · exact Or.inl h1
  right := Or.inl fun y hy => h.right y hy.le

theorem Emb.ne_pole {ζ : SphereMap} (h : Emb ζ) (y : ℝ) : ζ (realPt y) ≠ pole := fun e =>
  OnePoint.coe_ne_infty (y : ℂ) (h.inj (realPt_mem y) N17_2Chart.pole_mem (e.trans h.inf.symm))

theorem Emb.continuous_re {ζ : SphereMap} (h : Emb ζ) :
    Continuous fun y : ℝ => (value (ζ (realPt y))).re := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  have h1 : ContinuousAt (fun y : ℝ => ζ (realPt y)) y := by
    have h2 : Tendsto realPt (𝓝 y) (𝓝[closure half] (realPt y)) :=
      tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.comp Complex.continuous_ofReal).tendsto y,
        Eventually.of_forall realPt_mem⟩
    exact (h.cont _ (realPt_mem y)).tendsto.comp h2
  have h3 : ContinuousAt (fun y : ℝ => value (ζ (realPt y))) y :=
    ContinuousAt.comp (f := fun y : ℝ => ζ (realPt y)) (g := value)
      (N4_5.continuousAt_value (h.ne_pole y)) h1
  exact Complex.continuous_re.continuousAt.comp h3

theorem Emb.re_eq {ζ : SphereMap} {y z : ℝ} (e : ζ (realPt y) = realPt z) :
    (value (ζ (realPt y))).re = z := by
  rw [e]
  exact Complex.ofReal_re z

/-- An injective continuous function maps neighborhoods to neighborhoods. -/
theorem nhds_le_map {h : ℝ → ℝ} (hc : Continuous h) {y : ℝ} {J : Set ℝ} (hJ : J ∈ 𝓝 y)
    (hi : InjOn h J) : 𝓝 (h y) ≤ map h (𝓝 y) := by
  intro A hA
  obtain ⟨ε, hε, hεA⟩ := Metric.mem_nhds_iff.1 (inter_mem hJ (mem_map.1 hA))
  set δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hsub : Icc (y - δ) (y + δ) ⊆ J ∩ h ⁻¹' A := fun x hx => hεA (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> simp only [δ] at hx <;> linarith [hx.1, hx.2])
  have hyy : y - δ ≤ y + δ := by linarith
  have hmem : y ∈ Icc (y - δ) (y + δ) := ⟨by linarith, by linarith⟩
  rcases hc.continuousOn.strictMonoOn_of_injOn_Icc' hyy (hi.mono fun x hx => (hsub hx).1) with hm | hm
  · have h1 := hm ⟨le_rfl, hyy⟩ hmem (by linarith)
    have h2 := hm hmem ⟨hyy, le_rfl⟩ (by linarith)
    refine mem_of_superset (Icc_mem_nhds h1 h2) fun z hz => ?_
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc hyy hc.continuousOn hz
    exact (hsub hx).2
  · have h1 := hm ⟨le_rfl, hyy⟩ hmem (by linarith)
    have h2 := hm hmem ⟨hyy, le_rfl⟩ (by linarith)
    refine mem_of_superset (Icc_mem_nhds h2 h1) fun z hz => ?_
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc' hyy hc.continuousOn hz
    exact (hsub hx).2

section Comp

variable {s : Side} {f ζ : SphereMap} {P c : Curve}

/-- Off the piece, the composed chart is near the original side exactly when the first is. -/
theorem near_comp (hz : Piece s ζ c) {y z : ℝ} (e : ζ (realPt y) = realPt z)
    (hn : realPt z ∉ c.trace) : near s (f ∘ ζ) y ↔ near s f z := by
  set h : ℝ → ℝ := fun y => (value (ζ (realPt y))).re with hh
  have hcz : ContinuousAt (fun y : ℝ => ζ (realPt y)) y := by
    have h2 : Tendsto realPt (𝓝 y) (𝓝[closure half] (realPt y)) :=
      tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.comp Complex.continuous_ofReal).tendsto y,
        Eventually.of_forall realPt_mem⟩
    exact (hz.emb.cont _ (realPt_mem y)).tendsto.comp h2
  have hc : Continuous h := hz.emb.continuous_re
  have hy : h y = z := Emb.re_eq e
  have hloc : ∀ᶠ x in 𝓝 y, ζ (realPt x) = realPt (h x) := by
    have h1 : ∀ᶠ x in 𝓝 y, ζ (realPt x) ∉ c.trace :=
      hcz.eventually ((N9_8.isClosed_trace c).isOpen_compl.mem_nhds (by
        show ζ (realPt y) ∉ c.trace
        rwa [e]))
    filter_upwards [h1] with x hx
    have h2 : ∃ w : ℝ, ζ (realPt x) = realPt w := by
      rcases le_or_gt (s.sign * x) 0 with hs | hs
      · rcases hz.left x hs with ⟨w, -, hw⟩ | hw
        · exact ⟨w, hw.symm⟩
        · exact absurd hw hx
      · rcases hz.right with hr | hr
        · exact absurd (hr x hs) hx
        · obtain ⟨w, hw, -⟩ := hr x hs
          exact ⟨w, hw⟩
    obtain ⟨w, hw⟩ := h2
    rw [hw]
    show realPt w = realPt (h x)
    rw [show h x = w from Emb.re_eq hw]
  constructor
  · intro hne
    have hi : InjOn h {x | ζ (realPt x) = realPt (h x)} := by
      intro a ha b hb hab
      have h3 : ζ (realPt a) = ζ (realPt b) := by
        rw [show ζ (realPt a) = realPt (h a) from ha, show ζ (realPt b) = realPt (h b) from hb, hab]
      exact realPt_inj (hz.emb.inj (realPt_mem a) (realPt_mem b) h3)
    have h4 := nhds_le_map hc hloc hi
    rw [hy] at h4
    refine h4 ?_
    show ∀ᶠ x in 𝓝 y, f (realPt (h x)) ∈ s.physicalRay
    filter_upwards [hne, hloc] with x hx hx'
    rwa [Function.comp_apply, hx'] at hx
  · intro hne
    have h5 : Tendsto h (𝓝 y) (𝓝 z) := hy ▸ hc.tendsto y
    filter_upwards [h5.eventually hne, hloc] with x hx hx'
    rwa [Function.comp_apply, hx']

/-- On a piece without real intervals, the composed chart is nowhere near the original side. -/
theorem not_near_comp (hf : Emb f) (hz : Piece s ζ c)
    (hc : ∀ a b : ℝ, a < b → ∃ x ∈ Icc a b, realPt x ∉ c.trace) {y : ℝ} (hy0 : y ≠ 0)
    (h0 : ζ (realPt y) ≠ pt 0) (hm : ζ (realPt y) ∈ c.trace) : ¬ near s (f ∘ ζ) y := by
  intro hne
  set h : ℝ → ℝ := fun y => (value (ζ (realPt y))).re with hh
  have hcont : Continuous h := hz.emb.continuous_re
  have hreal : ∀ᶠ x in 𝓝 y, ζ (realPt x) = realPt (h x) := by
    filter_upwards [hne] with x hx
    have h2 : ∃ w : ℝ, ζ (realPt x) = realPt w := by
      rcases closed_cases (hz.emb.maps (realPt_mem x)) with h3 | h3 | h3
      · obtain ⟨w, -, hw⟩ := hx
        have h4 := hf.up h3
        rw [show f (ζ (realPt x)) = realPt w from hw.symm] at h4
        exact (realPt_not_half w h4).elim
      · exact (hz.emb.ne_pole x h3).elim
      · exact h3
    obtain ⟨w, hw⟩ := h2
    rw [hw, show h x = w from Emb.re_eq hw]
  have hy := hreal.self_of_nhds
  have hpos : 0 < s.sign * h y := by
    rw [hy] at hm h0
    rcases lt_trichotomy (s.sign * h y) 0 with h3 | h3 | h3
    · exact (disjoint_left.1 hz.walk.off hm (mem_opp.2 h3)).elim
    · rw [(mul_eq_zero.1 h3).resolve_left (sign_ne s), realPt_zero] at h0
      exact (h0 rfl).elim
    · exact h3
  have hev : ∀ᶠ x in 𝓝 y, ζ (realPt x) ∈ c.trace := by
    have h5 : ∀ᶠ x in 𝓝 y, 0 < s.sign * h x :=
      (continuous_const.mul hcont).continuousAt.eventually (lt_mem_nhds hpos)
    have h6 : ∀ᶠ x in 𝓝 y, 0 < (s.sign * y) * (s.sign * x) := by
      have h7 : 0 < (s.sign * y) * (s.sign * y) := mul_self_pos.2 (mul_ne_zero (sign_ne s) hy0)
      exact (continuous_const.mul (continuous_const.mul continuous_id)).continuousAt.eventually
        (lt_mem_nhds h7)
    filter_upwards [h5, h6, hreal] with x h7 h8 h9
    rcases le_or_gt (s.sign * x) 0 with hs | hs
    · rcases hz.left x hs with h10 | h10
      · rw [h9] at h10
        have := mem_opp.1 h10
        linarith
      · exact h10
    · rcases hz.right with hr | hr
      · exact hr x hs
      · have hs' : 0 < s.sign * y := pos_of_mul_pos_left h8 hs.le
        obtain ⟨z, hz1, hz2⟩ := hr y hs'
        rw [hz1] at hm
        exact (hz2 hm).elim
  obtain ⟨ε, hε, hεA⟩ := Metric.mem_nhds_iff.1 (hev.and hreal)
  have hsub : ∀ x ∈ Icc y (y + ε / 2), ζ (realPt x) ∈ c.trace ∧ ζ (realPt x) = realPt (h x) :=
    fun x hx => hεA (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2])
  have hyy : y ≤ y + ε / 2 := by linarith
  have hne' : h y ≠ h (y + ε / 2) := fun e => by
    have h3 : ζ (realPt y) = ζ (realPt (y + ε / 2)) := by
      rw [(hsub y ⟨le_rfl, hyy⟩).2, (hsub _ ⟨hyy, le_rfl⟩).2, e]
    have := realPt_inj (hz.emb.inj (realPt_mem _) (realPt_mem _) h3)
    linarith
  have hall : ∀ w ∈ uIcc (h y) (h (y + ε / 2)), realPt w ∈ c.trace := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := intermediate_value_uIcc hcont.continuousOn hw
    rw [uIcc_of_le hyy] at hx
    rw [← (hsub x hx).2]
    exact (hsub x hx).1
  obtain ⟨x, hx, hxn⟩ := hc _ _ (min_lt_max.2 hne')
  exact hxn (hall x hx)

/-- **The read wall after one more piece.** -/
theorem Hgt.comp {k : ℝ} {u : Wall} {b b' : ℝ → ℝ} (hb : Hgt k s u f b) (hf : Trav s f P)
    (hz : Piece s ζ c) (hc : ∀ a b : ℝ, a < b → ∃ x ∈ Icc a b, realPt x ∉ c.trace)
    (hb' : ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S,
      (∀ z, ζ (realPt y) = realPt z → realPt z ∉ c.trace → b' y = b z) ∧
      (ζ (realPt y) ∈ c.trace → b' y = -(s.sign * lam k))) : Hgt k s u (f ∘ ζ) b' := by
  obtain ⟨S, hS, h1⟩ := hb
  obtain ⟨S', hS', h2⟩ := hb'
  have hinj : Function.Injective fun y : ℝ => ζ (realPt y) := fun a b e =>
    realPt_inj (hz.emb.inj (realPt_mem a) (realPt_mem b) e)
  have hfin : ((fun y : ℝ => ζ (realPt y)) ⁻¹' (insert (pt 0) (realPt '' S))).Finite :=
    ((hS.image realPt).insert _).preimage hinj.injOn
  refine ⟨insert 0 (S' ∪ (fun y : ℝ => ζ (realPt y)) ⁻¹' (insert (pt 0) (realPt '' S))),
    (hS'.union hfin).insert 0, fun y hy => ?_⟩
  rw [mem_insert_iff, mem_union, not_or, not_or] at hy
  obtain ⟨hy0, hy1, hy2⟩ := hy
  have hy3 : ζ (realPt y) ≠ pt 0 := fun e => hy2 (Or.inl e)
  by_cases hm : ζ (realPt y) ∈ c.trace
  · have h3 := not_near_comp hf.emb hz hc hy0 hy3 hm
    have h4 : seen s u (f ∘ ζ) y = 0 := ite_eq_right h3
    have h5 : (f ∘ ζ) (realPt y) ∉ s.opp.physicalRay := fun h =>
      disjoint_left.1 hz.walk.off hm (hf.of_opp (hz.emb.maps (realPt_mem y)) h)
    refine ⟨fun h => absurd h h5, fun _ => ?_, fun _ _ => h4.le⟩
    rw [h4, (h2 y hy1).2 hm]
    ring
  · have h3 : ∃ z : ℝ, ζ (realPt y) = realPt z ∧ (s.sign * y < 0 → s.sign * z < 0) := by
      rcases le_or_gt (s.sign * y) 0 with hs | hs
      · rcases hz.left y hs with ⟨w, hw, hw'⟩ | hw
        · exact ⟨w, hw'.symm, fun _ => mem_opp.1 ⟨w, hw, rfl⟩⟩
        · exact absurd hw hm
      · rcases hz.right with hr | hr
        · exact absurd (hr y hs) hm
        · obtain ⟨w, hw, -⟩ := hr y hs
          exact ⟨w, hw, fun h => absurd h (not_lt.2 hs.le)⟩
    obtain ⟨z, e, hzs⟩ := h3
    have hzn : realPt z ∉ c.trace := e ▸ hm
    have hzS : z ∉ S := fun h => hy2 (Or.inr ⟨z, h, e.symm⟩)
    have h4 : seen s u (f ∘ ζ) y = seen s u f z := by
      unfold seen
      rw [Function.comp_apply, e]
      exact if_congr (near_comp hz e hzn) rfl rfl
    obtain ⟨h5, h6, h7⟩ := h1 z hzS
    rw [Function.comp_apply, e, h4, (h2 y hy1).1 z e hzn]
    exact ⟨h5, h6, fun h => h7 (hzs h)⟩

end Comp

theorem near_aff {s : Side} {f : SphereMap} {a c : ℝ} (ha : 0 < a) (y : ℝ) :
    near s (f ∘ aff a c) y ↔ near s f (a * y + c) := by
  let e : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ a ha.ne').trans (Homeomorph.addRight c)
  have h1 : ∀ x : ℝ, aff a c (realPt x) = realPt (e x) := fun x => by
    show pt ((a : ℂ) * x + c) = pt ((a * x + c : ℝ) : ℂ)
    push_cast
    rfl
  have h2 : map e (𝓝 y) = 𝓝 (a * y + c) := e.map_nhds_eq y
  unfold near
  rw [← h2, eventually_map]
  simp only [Function.comp_apply, h1]

theorem aff_realPt (a c y : ℝ) : aff a c (realPt y) = realPt (a * y + c) := by
  show pt ((a : ℂ) * y + c) = pt ((a * y + c : ℝ) : ℂ)
  push_cast
  rfl

theorem seen_aff {s : Side} {u : Wall} {f : SphereMap} {a c : ℝ} (ha : 0 < a) (y : ℝ) :
    seen s u (f ∘ aff a c) y = seen s u f (a * y + c) := by
  unfold seen
  rw [Function.comp_apply, aff_realPt]
  exact if_congr (near_aff ha y) rfl rfl

theorem finite_aff {a c : ℝ} (ha : 0 < a) {S : Set ℝ} (hS : S.Finite) :
    ((fun y : ℝ => a * y + c) ⁻¹' S).Finite :=
  hS.preimage fun x _ y _ e => mul_left_cancel₀ ha.ne' (add_right_cancel e)

/-- **The read wall after an affine map.** -/
theorem Hgt.aff {k : ℝ} {s : Side} {u : Wall} {f : SphereMap} {b : ℝ → ℝ} (hb : Hgt k s u f b)
    {a c : ℝ} (ha : 0 < a) (h : ∃ S : Set ℝ, S.Finite ∧ ∀ z ∉ S, 0 ≤ s.sign * z →
      s.sign * z < s.sign * c → f (realPt z) ∉ s.opp.physicalRay → seen s u f z ≤ 0) :
    Hgt k s u (f ∘ N17_2Chart.aff a c) fun y => b (a * y + c) := by
  obtain ⟨S, hS, h1⟩ := hb
  obtain ⟨S', hS', h2⟩ := h
  refine ⟨(fun y : ℝ => a * y + c) ⁻¹' (S ∪ S'), finite_aff ha (hS.union hS'), fun y hy => ?_⟩
  have hy1 : a * y + c ∉ S := fun h => hy (Or.inl h)
  have hy2 : a * y + c ∉ S' := fun h => hy (Or.inr h)
  obtain ⟨h3, h4, h5⟩ := h1 _ hy1
  rw [seen_aff ha, Function.comp_apply, aff_realPt]
  refine ⟨h3, h4, fun hs hn => ?_⟩
  rcases lt_or_ge (s.sign * (a * y + c)) 0 with h6 | h6
  · exact h5 h6 hn
  · refine h2 _ hy2 h6 ?_ hn
    have : s.sign * (a * y + c) = a * (s.sign * y) + s.sign * c := by ring
    rw [this]
    have := mul_neg_of_pos_of_neg ha hs
    linarith

end IGBlueprint.Lib.N7_3Fin
