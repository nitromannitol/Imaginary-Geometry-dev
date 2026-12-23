import IGBlueprint.Lib.N78_MvmTxt
import IGBlueprint.Lib.N51_2FinChr
import IGBlueprint.Lib.N43_5FinMovC
import IGBlueprint.Lib.N43_3FinField

/-!
# Node 78.1, `CornerStep`: reflection in the imaginary axis

`mf`, `ma`, `mg`: the reflected map, argument, function. All premises of `CornerStep` pass to the reflected lines, and the cusp passes back with its two lines
exchanged.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped Real

namespace IGBlueprint.Lib.N78_Mvq

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mva IGBlueprint.Lib.N78_Mvm
open IGBlueprint.Lib.N51_2Fin (mir mir_run)

local notation "I" => unitInterval

def mf (φ : ℂ → ℂ) : ℂ → ℂ := fun w => -star (φ (-star w))
def mg (g : ℂ → ℝ) : ℂ → ℝ := fun w => -g (-star w)
def mT (T : Set ℂ) : Set ℂ := {z | -star z ∈ T}

theorem jj (z : ℂ) : -star (-star z) = z := by rw [star_neg, star_star, neg_neg]
theorem jr (x : ℝ) : -star ((x : ℝ) : ℂ) = ((-x : ℝ) : ℂ) := by simp
theorem jH {z : ℂ} (hz : z ∈ H) : -star z ∈ H := N43_3Fin.sigma_H hz
theorem jH' {z : ℂ} : -star z ∈ H ↔ z ∈ H := ⟨fun h => by simpa only [jj] using jH h, jH⟩
theorem jc : Continuous fun z : ℂ => -star z := continuous_star.neg
theorem mf_mf (φ : ℂ → ℂ) : mf (mf φ) = φ := funext fun w => by simp only [mf, jj]
theorem mg_mg (g : ℂ → ℝ) : mg (mg g) = g := funext fun w => by simp only [mg, jj, neg_neg]
theorem mT_mT (T : Set ℂ) : mT (mT T) = T := by ext z; show -star (-star z) ∈ T ↔ _; rw [jj]
theorem mf_real (φ : ℂ → ℂ) (x : ℝ) : mf φ x = -star (φ ((-x : ℝ) : ℂ)) := by show -star (φ (-star (x : ℂ))) = _; rw [jr]

theorem mir_tr (c : Curve) : (mir c).finiteTrace = mT c.finiteTrace := by
  ext z
  show pt z ∈ (mir c).trace ↔ pt (-star z) ∈ c.trace
  rw [← N1_1.mirror_pt]
  constructor
  · rintro ⟨v, hv, e⟩; exact ⟨v, hv, by rw [← e, mir_run, N1_1.mirror_mirror]⟩
  · rintro ⟨v, hv, e⟩; exact ⟨v, hv, by rw [mir_run, e, N1_1.mirror_mirror]⟩

theorem mir_run' {φ : ℂ → ℂ} {c : Curve} {x v : ℝ} (h : pt (φ ((-x : ℝ) : ℂ)) = c.run v) : pt (mf φ x) = (mir c).run v := by
  rw [mf_real, ← N1_1.mirror_pt, h, mir_run]

theorem half_mir {c : Curve} {v : ℝ} : (mir c).run v ∈ half ↔ c.run v ∈ half := by rw [mir_run]; exact N5_4.mirror_mem_half_iff _

theorem mir_image {c : Curve} (J : Set ℝ) : (mir c).run '' J = mirror ⁻¹' (c.run '' J) := by
  ext z
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, by rw [mir_run, N1_1.mirror_mirror]⟩
  · rintro ⟨v, hv, e⟩; exact ⟨v, hv, by rw [mir_run, e, N1_1.mirror_mirror]⟩

theorem mirror_inj : Injective mirror := LeftInverse.injective N1_1.mirror_mirror

theorem closed_mir {c : Curve} (h : c.trace ⊆ closure half) : (mir c).trace ⊆ closure half := by
  rintro _ ⟨v, hv, rfl⟩
  rw [mir_run]
  exact map_mem_closure N1_1.iso_mirror.continuous (h ⟨v, hv, rfl⟩) fun z hz => (N5_4.mirror_mem_half_iff z).2 hz

theorem merge_mir {Y L : Curve} {u t : ℝ} (M : Merge Y L u t) : Merge (mir Y) (mir L) u t where
  simple := fun x hx y hy e => M.simple hx hy (mirror_inj (by simpa only [mir_run] using e))
  start := fun h => M.start (half_mir.1 h)
  closed := closed_mir M.closed
  hu := M.hu
  inside := fun v hv => half_mir.2 (M.inside v hv)
  ht := M.ht
  hit := by rw [mir_run, mir_run, M.hit]
  off := fun v hv => by
    show _ ∉ (N51_2Fin.mir L).run '' I
    rw [mir_image, mem_preimage, mir_run, N1_1.mirror_mirror]; exact M.off v hv
  after := by rw [mir_image, mir_image]; exact preimage_mono M.after
  near := by
    obtain ⟨t₁, h1, h2⟩ := M.near
    exact ⟨t₁, h1, by rw [mir_image, mir_image]; exact preimage_mono h2⟩
  line := closed_mir M.line
  inner := fun v hv h => half_mir.2 (M.inner v hv fun e => h (by
    show _ = (N51_2Fin.mir L).run 1
    rw [mir_run, mir_run]; exact congrArg mirror e))
  finish := fun h => M.finish (half_mir.1 h)
  once := fun v hv e => M.once v hv (mirror_inj (by simpa only [mir_run] using e))
  inj := fun x hx y hy e => M.inj hx hy (mirror_inj (by simpa only [mir_run] using e))

/-! ### Maps -/

variable {φ : ℂ → ℂ} {a g g' : ℂ → ℝ} {q s t v : ℝ} {T S : Set ℂ} {z₀ : ℂ}

theorem mf_diff (h : DifferentiableOn ℂ φ H) : DifferentiableOn ℂ (mf φ) H := fun z hz => by
  have h1 : DifferentiableAt ℂ (fun v => φ (-v)) (star z) :=
    (h.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (jH hz))).comp _ differentiableAt_id.neg
  have h3 : DifferentiableAt ℂ (fun v => star (φ (-star v))) z := by
    have := h1.star_star
    rw [star_star] at this
    exact this
  exact h3.neg.differentiableWithinAt

theorem mf_inj (h : InjOn φ H) : InjOn (mf φ) H := fun _ hz _ hw e =>
  star_injective (neg_injective (h (jH hz) (jH hw) (star_injective (neg_injective e))))

theorem mf_lift (h : Lift H φ a) : Lift H (mf φ) (mg a) := by
  refine ⟨(h.1.comp jc.continuousOn fun z hz => jH hz).neg, fun z hz => ?_⟩
  rw [show deriv (mf φ) z = star (deriv φ (-star z)) from N43_5Fin.deriv_mirror φ z]
  obtain ⟨m1, m2⟩ := h.2 _ (jH hz)
  refine ⟨star_ne_zero.2 m1, ?_⟩
  rw [norm_star]
  conv_lhs => rw [m2]
  show (starRingEnd ℂ) _ = _
  rw [map_mul, Complex.conj_ofReal, show mg a z = -a (-star z) from rfl, N20_2.cis_neg_eq_conj]

theorem jneg {x : ℝ} (hx : x ∈ Ioo (-t) (-s)) : -x ∈ Ioo s t := ⟨by linarith [hx.2], by linarith [hx.1]⟩

theorem mf_cont (h : ContinuousOn φ (H ∪ bar s t)) : ContinuousOn (mf φ) (H ∪ bar (-t) (-s)) := by
  refine jc.comp_continuousOn (h.comp jc.continuousOn ?_)
  rintro z (hz | ⟨x, hx, rfl⟩)
  · exact .inl (jH hz)
  · exact .inr ⟨-x, jneg hx, (jr x).symm⟩

theorem mf_maps (h : MapsTo φ H (H \ T)) : MapsTo (mf φ) H (H \ mT T) := fun w hw =>
  ⟨jH (h (jH hw)).1, fun h' => (h (jH hw)).2 (by have h2 : -star (mf φ w) ∈ T := h'; simpa only [mf, jj] using h2)⟩

def jhom : ℂ ≃ₜ ℂ where
  toFun z := -star z
  invFun z := -star z
  left_inv := jj
  right_inv := jj
  continuous_toFun := jc
  continuous_invFun := jc

theorem mf_img (hz : z₀ ∈ H \ T) (h : φ '' H = connectedComponentIn (H \ T) z₀) :
    -star z₀ ∈ H \ mT T ∧ mf φ '' H = connectedComponentIn (H \ mT T) (-star z₀) := by
  have e1 : jhom '' (H \ T) = H \ mT T := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨jH hw.1, fun h' => hw.2 (by have h2 : -star (-star w) ∈ T := h'; rwa [jj] at h2)⟩
    · intro hw; exact ⟨-star z, ⟨jH hw.1, hw.2⟩, jj z⟩
  refine ⟨e1 ▸ ⟨z₀, hz, rfl⟩, ?_⟩
  have e2 := jhom.image_connectedComponentIn hz
  rw [e1] at e2
  refine Eq.trans ?_ e2
  rw [← h]
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨φ (-star w), ⟨_, jH hw, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨-star w, jH hw, by show -star (φ (-star (-star w))) = _; rw [jj]; rfl⟩

theorem jlim (x : ℝ) : Tendsto (fun w : ℂ => -star w) (𝓝[H] (x : ℂ)) (𝓝[H] ((-x : ℝ) : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with w hw using jH hw⟩
  rw [← jr]; exact (jc.tendsto _).mono_left nhdsWithin_le_nhds

theorem mir_val (h : HasVal q g φ a s t v) : HasVal q (mg g) (mf φ) (mg a) (-t) (-s) (-v) := fun x hx => by
  refine ((h (-x) (jneg hx)).comp (jlim x)).neg.congr fun w => ?_
  simp only [Function.comp_apply, mg, mf, jj]; ring

theorem mir_val' (h : HasVal q (mg g) (mf φ) (mg a) s t v) : HasVal q g φ a (-t) (-s) (-v) := by
  have := mir_val h
  rwa [mg_mg, mg_mg, mf_mf] at this

theorem mir_same (h : Same S T g g') : Same (mT S) (mT T) (mg g) (mg g') := by
  intro φ hd hi hm s t hc hS x hx
  have h1 := h (mf φ) (mf_diff hd) (mf_inj hi) (by have := mf_maps hm; rwa [mT_mT] at this) (-t) (-s) (mf_cont hc) (fun z hz => by
    rw [mf_real]
    rcases hS (-z) (jneg hz) with h | h
    · exact .inl h
    · exact .inr (by simpa using h)) (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h2 := (h1.comp (by have := jlim x; exact this)).neg
  rw [neg_zero] at h2
  refine h2.congr fun w => ?_
  simp only [Function.comp_apply, mg, mf, jj]; ring

theorem mir_side {c : Curve} (h : SideValues q T g c 0) : SideValues q (mT T) (mg g) (mir c) 0 := by
  intro z₀ hz φ hd hi him a la s t hst hc τ hτ hτc
  obtain ⟨k1, k2⟩ := mf_img hz him
  rw [mT_mT] at k1 k2
  have hneg : ∀ {x}, x ∈ Ioo (-t) (-s) → -x ∈ Ioo s t := fun hx => jneg hx
  obtain ⟨h1, h2⟩ := h _ k1 (mf φ) (mf_diff hd) (mf_inj hi) k2 (mg a) (mf_lift la) (-t) (-s) (by linarith) (mf_cont hc) (fun x => τ (-x)) (fun x hx => by
      obtain ⟨a1, a2, a3⟩ := hτ (-x) (hneg hx)
      refine ⟨by rw [mf_real]; exact jH a1, a2, ?_⟩
      have := mir_run' a3
      rwa [N51_2Fin.mir_mir] at this) (hτc.comp continuousOn_neg fun x hx => hneg hx)
  constructor
  · intro hm
    obtain ⟨k, hk⟩ := h2 fun x hx y hy h => hm (hneg hy) (hneg hx) (neg_lt_neg h)
    refine ⟨-k, fun x hx => ?_⟩
    have := mir_val (v := lam q - 0 * chi q + 2 * π * chi q * (k : ℝ)) hk x (by rwa [neg_neg, neg_neg])
    rw [mg_mg, mf_mf] at this
    rw [show -lam q - 0 * chi q + 2 * π * chi q * ((-k : ℤ) : ℝ) = -(lam q - 0 * chi q + 2 * π * chi q * (k : ℝ)) by push_cast; ring]
    exact this
  · intro hm
    obtain ⟨k, hk⟩ := h1 fun x hx y hy h => hm (hneg hy) (hneg hx) (neg_lt_neg h)
    refine ⟨-k, fun x hx => ?_⟩
    have := mir_val (v := -lam q - 0 * chi q + 2 * π * chi q * (k : ℝ)) hk x (by rwa [neg_neg, neg_neg])
    rw [mg_mg, mf_mf] at this
    rw [show lam q - 0 * chi q + 2 * π * chi q * ((-k : ℤ) : ℝ) = -(-lam q - 0 * chi q + 2 * π * chi q * (k : ℝ)) by push_cast; ring]
    exact this

theorem mir_tip {Y : Curve} {σ : ℝ} {ψ : ℂ → ℂ} {b : ℂ → ℝ} {yl yr : ℝ → ℝ} (h : Tip q g Y σ ψ b yl yr) :
    Tip q (mg g) (mir Y) σ (mf ψ) (mg b) (fun v => -yr v) (fun v => -yl v) where
  chart := by
    obtain ⟨z₀, hz, hd, hi, him, hl⟩ := h.chart
    obtain ⟨k1, k2⟩ := mf_img hz him
    rw [mir_tr]
    exact ⟨_, k1, mf_diff hd, mf_inj hi, k2, mf_lift hl⟩
  cont := by
    refine jc.comp_continuousOn (h.cont.comp jc.continuousOn ?_)
    rintro z (hz | ⟨x, hx, rfl⟩)
    · exact .inl (jH hz)
    · exact .inr ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, (jr x).symm⟩
  contL := h.contR.neg
  contR := h.contL.neg
  mono := fun x hx y hy e => neg_lt_neg (h.anti hx hy e)
  anti := fun x hx y hy e => neg_lt_neg (h.mono hx hy e)
  tip := by simp only [h.tip]
  left := fun τ hτ => mir_run' (by rw [neg_neg]; exact h.right τ hτ)
  right := fun τ hτ => mir_run' (by rw [neg_neg]; exact h.left τ hτ)
  valL := mir_val h.valR
  valR := by have := mir_val h.valL; rwa [neg_neg] at this

theorem mir_cusp {c₁ c₂ : Curve} {z : Sph} (h : CuspTie q (mT T) (mg g) (mir c₁) (mir c₂) (mirror z)) : CuspTie q T g c₂ c₁ z := by
  rintro φ a ⟨z₀, hz, hd, hi, him, hl⟩ s x₀ t h1 h2 hc hx ⟨τ₂, ⟨c2, r2⟩, m2⟩ ⟨τ₁, ⟨c1, r1⟩, m1⟩
  obtain ⟨k1, k2⟩ := mf_img hz him
  obtain ⟨k, v1, v2⟩ := h (mf φ) (mg a) ⟨_, k1, mf_diff hd, mf_inj hi, k2, mf_lift hl⟩ (-t) (-x₀) (-s) (by linarith) (by linarith) (mf_cont hc)
    (by rw [mf_real, neg_neg, ← N1_1.mirror_pt, hx])
    ⟨fun x => τ₁ (-x), ⟨c1.comp continuousOn_neg fun x hx => jneg hx, fun x hx => by
      obtain ⟨a1, a2, a3⟩ := r1 (-x) (jneg hx)
      exact ⟨by rw [mf_real]; exact jH a1, a2, mir_run' a3⟩⟩, fun x hx y hy h => m1 (jneg hy) (jneg hx) (neg_lt_neg h)⟩
    ⟨fun x => τ₂ (-x), ⟨c2.comp continuousOn_neg fun x hx => jneg hx, fun x hx => by
      obtain ⟨a1, a2, a3⟩ := r2 (-x) (jneg hx)
      exact ⟨by rw [mf_real]; exact jH a1, a2, mir_run' a3⟩⟩, fun x hx y hy h => m2 (jneg hy) (jneg hx) (neg_lt_neg h)⟩
  have w1 := mir_val' v1
  have w2 := mir_val' v2
  rw [neg_neg, neg_neg] at w1 w2
  refine ⟨-(k + 1), ?_, ?_⟩
  · rw [show -lam q - 2 * π * chi q * ((-(k + 1) : ℤ) : ℝ) = -(lam q - 2 * π * chi q * ((k : ℝ) + 1)) by push_cast; ring]; exact w2
  · rw [show lam q - 2 * π * chi q * (((-(k + 1) : ℤ) : ℝ) + 1) = -(-lam q - 2 * π * chi q * (k : ℝ)) by push_cast; ring]; exact w1

end IGBlueprint.Lib.N78_Mvq
