import IGBlueprint.Lib.N8_4FinIni

/-!
# Node 8.4: the payoff at the end of the first pass

`up_end`: along related states finished by the same curve, the value of the second pass is lower
semicontinuous, with one additional piece.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_4Fin

open IGBlueprint IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Emb realPt_mem sign_ne sign_opp)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {k : ℝ} {s : Side} {T : ℕ → ℝ ≃o ℝ} {I : ℕ → Set ℝ} {X : ℕ → St} {x : St} {y : ℝ} {n : ℕ → ℝ}
  {β : ℝ}

/-- What `turn2` uses beyond the last curve. -/
def Tq (k : ℝ) (s : Side) (β : ℝ) (us : ℕ → Wall) (u : Wall) (T : ℕ → ℝ ≃o ℝ) (I : ℕ → Set ℝ)
    (X : ℕ → St) (x : St) (y : ℝ) (c : Curve) : Prop :=
  ∃ (θ : SphereMap) (Θ : ℝ ≃o ℝ) (B : Word → ℝ → ℝ), Tp s c θ Θ ∧ (∀ j, Ok k s (us j) θ B (X j)) ∧
    Ok k s u θ B x ∧
    (∀ᶠ j in atTop, ∃ S : Set ℝ, S.Finite ∧ ∀ z ∉ S,
      (T j (Θ z) ∈ I j → B (X j).2.1 (Θ.symm (T j (Θ z))) = -(s.sign * lam k)) ∧
      (T j (Θ z) ∉ I j → B (X j).2.1 (Θ.symm (T j (Θ z))) = B x.2.1 z)) ∧
    ∀ᶠ r in 𝓝[>] (s.sign * Θ.symm y), B x.2.1 (s.sign * r) = s.sign * lam k * (β - 1)

theorem opp_ray {s : Side} {z : ℝ} : z ∈ s.opp.ray ↔ s.sign * z < 0 := by
  show 0 < s.opp.sign * z ↔ _
  rw [sign_opp, neg_mul, neg_pos]

theorem reO_right (s : Side) (A : ℝ ≃o ℝ) (y : ℝ) :
    Tendsto (reO s A) (𝓝[>] (s.sign * A.symm y)) (𝓝[>] (s.sign * y)) := by
  have h3 : map (reO s A) (𝓝[>] (s.sign * A.symm y)) = 𝓝[>] (reO s A (s.sign * A.symm y)) :=
    map_nhdsGT _ _
  rw [reO_apply, ss, A.apply_symm_apply] at h3
  exact h3.le

theorem tq_active (h : Rl k s T I X x) (hb : Bt k s β T I X x y n) {us : ℕ → Wall} {u : Wall}
    (hX : ∀ j, Inv k s (us j) (X j)) (hx : Inv k s u x) (hr : x.2.1.ready) {a : Stage}
    (ha : N7_3Fin.Fit s x.2.1 a) (hl : a.life = ⊤) : Tq k s β us u T I X x y a.path := by
  obtain ⟨θ, Θ, B, h1, h2, h3⟩ := tp_active k ha hl
  refine ⟨θ, Θ, B, h1, fun j => h3 _ _ (hX j), h3 _ _ hx, ?_, ?_⟩
  · have h0 : Θ.symm 0 = 0 := by rw [← h1.zero, Θ.symm_apply_apply, h1.zero]
    filter_upwards [h.hts, h.ze hr, hb.In, hb.nT] with j ⟨S, hS, h4⟩ ⟨h5, h6⟩ h7 h8
    refine ⟨Θ ⁻¹' S, hS.preimage Θ.injective.injOn, fun z hz => ?_⟩
    have h9 := h4 _ hz
    have e1 : Θ.symm (T j (Θ z)) ∈ s.opp.ray ↔ z ∈ s.opp.ray := by
      rw [ray_mv h0, ray_mv h5, ray_mv h1.zero]
    constructor
    · intro h10
      have h11 : Θ.symm (T j (Θ z)) ∈ s.opp.ray := by
        rw [ray_mv h0, opp_ray]
        refine lt_of_le_of_ne ?_ fun e => ?_
        · rw [h7] at h10
          exact h10.2.trans h8.2
        · rw [(mul_eq_zero.1 e).resolve_left (sign_ne s)] at h10
          exact h6 h10
      rw [h2, ite_eq_left h11, Θ.apply_symm_apply]
      exact h9.1 h10
    · intro h10
      rw [h2, h2, Θ.apply_symm_apply, h9.2 h10]
      simp only [e1]
  · have h4 : s.sign * Θ.symm y < 0 := by
      rw [← opp_ray, ray_mv (by rw [← h1.zero, Θ.symm_apply_apply, h1.zero] : Θ.symm 0 = 0), opp_ray]
      exact lt_of_le_of_ne hb.yo (mul_ne_zero (sign_ne s) (hb.nz hr))
    filter_upwards [(reO_right s Θ y).eventually hb.near,
      (gt_mem_nhds h4 : ∀ᶠ r : ℝ in 𝓝 (s.sign * Θ.symm y), r < 0).filter_mono nhdsWithin_le_nhds] with r h5 h6
    rw [reO_apply, ss] at h5
    rw [h2, ite_eq_left (by rw [opp_ray, ss]; exact h6), h5]

theorem tq_ray (hk : ordinary k) (h : Rl k s T I X x) (hb : Bt k s β T I X x y n) {us : ℕ → Wall}
    {u : Wall} (hX : ∀ j, Inv k s (us j) (X j)) (hx : Inv k s u x) (hr : ¬ x.2.1.ready)
    (hE : sit s x.2.1 = ∅) (hrX : ∀ j, ¬ (X j).2.1.ready) (hEX : ∀ j, sit s (X j).2.1 = ∅) :
    Tq k s β us u T I X x y (alongRay s) := by
  have key : ∀ {v : Wall} {z : St}, Inv k s v z → ¬ z.2.1.ready → sit s z.2.1 = ∅ →
      Ok k s v id (fun w => w.heights k) z := fun {v z} hz h1 h2 =>
    ⟨⟨z.2.1.breaks, fun y hy => N7_3Fin.breaks_valid z.2.1 k y hy⟩, hz.hgt,
      N7_3Fin.low_ray hk hz.ord hz.hgt h1 h2⟩
  refine ⟨id, OrderIso.refl ℝ, fun w => w.heights k, ⟨N7_3Fin.last_alongRay s, fun _ _ => rfl, rfl⟩,
    fun j => key (hX j) (hrX j) (hEX j), key hx hr hE, ?_, hb.near⟩
  filter_upwards [h.hts] with j h1
  exact h1

/-- The windows of the first pass contain no sites ahead. -/
theorem sit_empty (h : Rl k s T I X x) (hb : Bt k s β T I X x y n) (hE : sit s x.2.1 = ∅) :
    ∀ᶠ j in atTop, sit s (X j).2.1 = ∅ := by
  filter_upwards [h.sts, hb.In, hb.nT] with j h1 h2 h3
  refine eq_empty_of_forall_notMem fun q hq => ?_
  obtain ⟨z, rfl⟩ := (T j).surjective q
  have h4 : 0 < s.sign * T j z := hq.2
  have h5 : T j z ∉ I j := fun h => by
    rw [h2] at h
    linarith [h.2, h3.2]
  have h6 := (h1 z h5).1 hq
  rw [hE] at h6
  exact h6

/-- The payoffs of the second passes. -/
theorem payC_dn {g : Curve → ℝ≥0∞} (hg : Continuous g) {A : ℕ → Curve} {a : Curve}
    (hA : ∀ j, Emb (ret s (A j))) (ha : Emb (ret s a)) (hR : CC (fun j => ret s (A j)) (ret s a)) :
    PayC (fun j => dnPay g s (A j)) (dnPay g s a) := by
  intro ns hns D D₀ hD hDs hD₀
  have hex : ContinuousOn exchange (closure half) := N17_2Rev.continuous_exchange.continuousOn
  have hcomp : ∀ {f : SphereMap}, Emb f → ContinuousOn (f ∘ exchange) (closure half) := fun hf =>
    hf.cont.comp hex N17_2Raw.mapsTo_exchange
  have h2 := ((hR.sub hns).comp (CC.const hex) (fun _ => N17_2Raw.mapsTo_exchange)
    N17_2Raw.mapsTo_exchange).map (fun j => hcomp (hA (ns j))) (hcomp ha) hD hDs hD₀
  exact ((hg.comp N17_2Rev.continuous_rev).tendsto _).comp h2

/-- **The end of the first pass.** -/
theorem up_end (hk : ordinary k) (hF : AeFit k s.opp) {g : Curve → ℝ≥0∞} (hg : Continuous g) (m : ℕ)
    {us : ℕ → Wall} {u : Wall} (hβ : β < 0) (h : Rl k s T I X x) (hb : Bt k s β T I X x y n)
    (hX : ∀ j, Inv k s (us j) (X j)) (hx : Inv k s u x) {c : Curve} (hq : Tq k s β us u T I X x y c)
    (hGX : ∀ j, GG k s g (1 + m) (us j) (arcOf (X j) c)) (hGx : GG k s g m u (arcOf x c)) :
    Ψ k s g m u (arcOf x c) ≤ liminf (fun j => Ψ k s g (1 + m) (us j) (arcOf (X j) c)) atTop := by
  obtain ⟨θ, Θ, B, hT, oX, ox, hB, hN⟩ := hq
  obtain ⟨⟨h₀, hh⟩, hgx⟩ := hGx
  choose hs' hgX using hGX
  choose hs hhs using hs'
  obtain ⟨r1, r2, r3, r5, r6, r7, T', α, hTn, hα, hrem⟩ := turn2 hk hβ.ne hT h hb hX hx oX ox hB hN
    (p := upPass k s u h₀) (ps := fun j => upPass k s (us j) (hs j)) ⟨rfl, rfl, rfl, hh⟩
    fun j => ⟨rfl, rfl, rfl, hhs j⟩
  have e0 : (upPass k s u h₀).remaining = remOf s u (arcOf x c) := by rw [remOf_eq, hh]; rfl
  have e1 : ∀ j, (upPass k s (us j) (hs j)).remaining = remOf s (us j) (arcOf (X j) c) :=
    fun j => by rw [remOf_eq, hhs j]; rfl
  have c0 : (upPass k s u h₀).retained.chart = ret s (arcOf x c) := by
    unfold Pass.retained ret; rw [hh]; rfl
  have c1 : ∀ j, (upPass k s (us j) (hs j)).retained.chart = ret s (arcOf (X j) c) :=
    fun j => by unfold Pass.retained ret; rw [hhs j]; rfl
  rw [e0] at r1 r3 hrem
  simp only [e1] at r2 hrem
  rw [c0] at r5 r7
  simp only [c1] at r6 r7
  refine dn_low hk hF (c := -2 - (remOf s u (arcOf x c)).bottom) (by rw [r3]; linarith)
    (payC_dn hg r6 r5 r7) m (dr_flip hk r1 hTn hα hrem) (fun j => inv_ini (flip_valid (r2 j)))
    (inv_ini (flip_valid r1)) hgX hgx

end IGBlueprint.Lib.N8_4Fin
