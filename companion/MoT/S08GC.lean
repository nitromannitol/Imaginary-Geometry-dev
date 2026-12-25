import MoT.S08GB
import MoT.S08GA
import MoT.S08GDef

/-!
# Piece 8g, part C: the strip chart of the slit plane exists, with its wall coordinates

`exists_base`: for a proper line `L` below its translate without contacts there is a chart `ψ` of the slit plane `{z | z ≠ 0, 1/z ∉ exp L}`
from the strip with `-∞ ↦ 0`, `+∞ ↦ ∞`, whose inverse has the corresponding limits, and whose two banks are run by `1 / exp L`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology Metric IGBlueprint IGBlueprint.Lib
open scoped Real

namespace MoT.S08G
open Anc8 MoT.S08C MoT.S08D
open IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

/-- The inverse of an injective continuous map on a compact set is continuous. -/
theorem continuousOn_invFunOn {K : Set ℂ} {f : ℂ → ℂ} (hK : IsCompact K) (hf : ContinuousOn f K) (hi : InjOn f K) :
    ContinuousOn (Function.invFunOn f K) (f '' K) := by
  rw [continuousOn_iff_isClosed]
  intro C hC
  refine ⟨f '' (C ∩ K), ((hK.inter_left hC).image_of_continuousOn (hf.mono inter_subset_right)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨h1, z, hz, rfl⟩
    refine ⟨⟨z, ⟨?_, hz⟩, rfl⟩, z, hz, rfl⟩
    have := hi.leftInvOn_invFunOn hz
    rwa [mem_preimage, this] at h1
  · rintro ⟨⟨z, ⟨h1, hz⟩, rfl⟩, h2⟩
    refine ⟨?_, h2⟩
    rwa [mem_preimage, hi.leftInvOn_invFunOn hz]

/-- The closed boundary points of the strip are those with a point of the circle as image. -/
theorem edge_cases {z : ℂ} (hz : z ∈ Sb) (hS : z ∉ S) : z.im = 0 ∨ z.im = π := by
  by_contra! h
  exact hS (mem_S.2 ⟨lt_of_le_of_ne hz.1 h.1.symm, lt_of_le_of_ne hz.2 h.2⟩)

theorem edge_le (x y : ℝ) : edge x y ≤ 𝓝[Sb] ((x : ℂ) + y * Complex.I) := nhdsWithin_mono _ S_sub

/-- What is known of the base chart. -/
structure Base (E : ℝ → ℂ) (ψ g : ℂ → ℂ) (x₁ x₂ : ℝ → ℝ) : Prop where
  diff : DifferentiableOn ℂ ψ S
  bij : BijOn ψ S {z | z ≠ 0 ∧ z⁻¹ ∉ range E}
  neg : Tendsto ψ endNeg (𝓝 0)
  pos : Tendsto ψ endPos (cocompact ℂ)
  inv : ∀ y ∈ {z | z ≠ 0 ∧ z⁻¹ ∉ range E}, g y ∈ S ∧ ψ (g y) = y
  gneg : Tendsto g (𝓝 0 ⊓ 𝓟 {z | z ≠ 0 ∧ z⁻¹ ∉ range E}) endNeg
  gpos : Tendsto g (cocompact ℂ ⊓ 𝓟 {z | z ≠ 0 ∧ z⁻¹ ∉ range E}) endPos
  run₁ : Descends x₁
  run₂ : Descends x₂
  low : ∀ s, Tendsto ψ (edge (x₁ s) 0) (𝓝 (E s)⁻¹)
  up : ∀ s, Tendsto ψ (edge (x₂ s) π) (𝓝 (E s)⁻¹)

theorem descends_of {x : ℝ → ℝ} (hc : Continuous x) (hi : Function.Injective x) (hs : Function.Surjective x)
    (h : Tendsto x atTop atBot) : Descends x := by
  refine ⟨(hc.strictMono_of_inj hi).resolve_left fun hm => ?_, hc, hs⟩
  obtain ⟨t, ht1, ht2⟩ := ((h.eventually_lt_atBot (x 0)).and (eventually_ge_atTop 0)).exists
  exact absurd (hm.monotone ht2) (not_le.2 ht1)

variable {L : ℝ → ℂ}

theorem exists_base (hL : ProperLine L) (hB : Below L (IGBlueprint.deck 1 ∘ L)) (hN : contactPairs L = ∅)
    (hinj : Function.Injective fun t => Complex.exp (L t)) :
    ∃ ψ g x₁ x₂, Base (fun t => Complex.exp (L t)) ψ g x₁ x₂ := by
  obtain ⟨p, φ, hp0, hpW, hpE, hφc, hφi, hφd, hφb, hφs⟩ := exists_jordan hL hB hN hinj
  set X : Set ℂ := {z | z ≠ 0 ∧ z⁻¹ ∉ range fun t => Complex.exp (L t)} with hX
  have hsq := sq_bijOn hL hB
  have hne : ∀ ζ ∈ Wd L, ζ - p ≠ 0 := fun ζ hζ h => hpW (sub_eq_zero.1 h ▸ hζ)
  have hW0 : ∀ ζ ∈ Wd L, ζ ≠ 0 := fun ζ hζ => Wd_ne hL hB hζ
  -- the two marks on the circle
  obtain ⟨a, ha, hφa⟩ : (0 : ℂ) ∈ φ '' sphere 0 1 := by rw [hφs]; exact Or.inl (Or.inr rfl)
  obtain ⟨b, hb, hφb'⟩ : (0 - p)⁻¹ ∈ φ '' sphere 0 1 := by rw [hφs]; exact Or.inl (Or.inl rfl)
  have ha' : ‖a‖ = 1 := mem_sphere_zero_iff_norm.1 ha
  have hb' : ‖b‖ = 1 := mem_sphere_zero_iff_norm.1 hb
  have hab : a ≠ b := fun h => inv_ne_zero (sub_ne_zero.2 hp0.symm) (by rw [← hφb', ← h, hφa])
  have aS := sphere_subset_closedBall ha
  have bS := sphere_subset_closedBall hb
  set M := mob a b with hM
  set N := bom a b with hNd
  have hMS := mob_bijOn ha' hb' hab
  have hMcl : ∀ z ∈ Sb, M z ∈ closedBall (0 : ℂ) 1 := fun z hz => mob_mem ha' hb' hab hz
  have hφ0 : ∀ w ∈ closedBall (0 : ℂ) 1, w ≠ a → φ w ≠ 0 := fun w hw h h' => h (hφi hw aS (h'.trans hφa.symm))
  have hφ1 : ∀ w ∈ closedBall (0 : ℂ) 1, w ≠ b → p + (φ w)⁻¹ ≠ 0 := fun w hw h h' => h (hφi hw bS (by
    rw [hφb', ← eq_neg_of_add_eq_zero_right h' |>.trans (zero_sub p).symm, inv_inv]))
  set κ : ℂ → ℂ := fun z => p + (φ (M z))⁻¹ with hκ
  have hκ0 : ∀ z ∈ Sb, κ z ≠ 0 := fun z hz => hφ1 _ (hMcl z hz) (mob_ne ha' hb' hab hz).2
  have hφMc : ContinuousOn (fun z => φ (M z)) Sb := hφc.comp (mob_cont ha' hb' hab) hMcl
  have hκc : ContinuousOn κ Sb := continuousOn_const.add (hφMc.inv₀ fun z hz => hφ0 _ (hMcl z hz) (mob_ne ha' hb' hab hz).1)
  have hκW : ∀ z ∈ S, κ z ∈ Wd L := fun z hz => by
    obtain ⟨ζ, hζ, h⟩ := hφb ▸ mem_image_of_mem φ (hMS.mapsTo hz)
    have h1 : κ z = ζ := by
      show p + (φ (M z))⁻¹ = ζ
      rw [← h]; simp
    rw [h1]; exact hζ
  set ψ : ℂ → ℂ := fun z => (κ z ^ 2)⁻¹ with hψ
  have hψc : ContinuousOn ψ Sb := (hκc.pow 2).inv₀ fun z hz => pow_ne_zero 2 (hκ0 z hz)
  have hXS : ∀ y, y ∈ X ↔ y⁻¹ ∈ Slit L := fun y => by
    simp only [hX, Slit, mem_ofPred_eq, mem_compl_iff, mem_insert_iff, inv_eq_zero, not_or, ← range_comp]; rfl
  -- the inverse
  set ρ : ℂ → ℂ := fun y => Function.invFunOn (fun ζ : ℂ => ζ ^ 2) (Wd L) y⁻¹ with hρ
  have hρW : ∀ y ∈ X, ρ y ∈ Wd L ∧ ρ y ^ 2 = y⁻¹ := fun y hy =>
    ⟨Function.invFunOn_mem (hsq.surjOn ((hXS y).1 hy)), Function.invFunOn_eq (hsq.surjOn ((hXS y).1 hy))⟩
  set φi := Function.invFunOn φ (closedBall 0 1) with hφid
  have hφic : ContinuousOn φi (φ '' closedBall 0 1) := continuousOn_invFunOn (isCompact_closedBall 0 1) hφc hφi
  have hφil : ∀ w ∈ closedBall (0 : ℂ) 1, φi (φ w) = w := fun w hw => hφi.leftInvOn_invFunOn hw
  set g : ℂ → ℂ := fun y => N (φi (ρ y - p)⁻¹) with hg
  have hgw : ∀ y ∈ X, φi (ρ y - p)⁻¹ ∈ ball (0 : ℂ) 1 ∧ φ (φi (ρ y - p)⁻¹) = (ρ y - p)⁻¹ := fun y hy => by
    obtain ⟨w, hw, h⟩ : (ρ y - p)⁻¹ ∈ φ '' ball 0 1 := by rw [hφb]; exact ⟨_, (hρW y hy).1, rfl⟩
    rw [← h, hφil w (ball_subset_closedBall hw)]; exact ⟨hw, rfl⟩
  have hinv : ∀ y ∈ X, g y ∈ S ∧ ψ (g y) = y := fun y hy => by
    obtain ⟨h1, h2⟩ := hgw y hy
    have h1' := mem_ball_zero_iff.1 h1
    refine ⟨bom_mem_S ha' hb' hab h1', ?_⟩
    simp only [hψ, hκ, hg]
    rw [hM, hNd, mob_bom_ball ha' hb' hab h1', h2, inv_inv, add_sub_cancel, (hρW y hy).2, inv_inv]
  have hρn : ∀ y ∈ X, ‖ρ y‖ = √(‖y‖⁻¹) := fun y hy => by
    rw [← norm_inv, ← (hρW y hy).2, norm_pow, Real.sqrt_sq (norm_nonneg _)]
  have hbij : BijOn ψ S X := by
    refine ⟨fun z hz => ?_, fun z hz z' hz' h => ?_, fun y hy => ⟨g y, hinv y hy⟩⟩
    · rw [hXS, hψ, inv_inv]; exact hsq.mapsTo (hκW z hz)
    · have h1 := hsq.injOn (hκW z hz) (hκW z' hz') (inv_injective h)
      have h2 := hφi (hMcl z (S_sub hz)) (hMcl z' (S_sub hz')) (inv_injective (add_left_cancel h1))
      exact hMS.injOn hz hz' h2
  have hmemS : ∀ z ∈ Sb, ‖M z‖ = 1 → z ∉ S := fun z _ h1 h2 => by
    have := mem_ball_zero_iff.1 (hMS.mapsTo h2)
    rw [h1] at this; exact lt_irrefl _ this
  -- one bank
  have wall : ∀ e : ℝ → ℂ, Continuous e → Function.Injective e → (∀ s, (e s - p)⁻¹ ∈ φ '' sphere 0 1) → (∀ s, e s ≠ p) → (∀ s, e s ≠ 0) →
      Tendsto e atTop (Bornology.cobounded ℂ) → ∃ y : ℝ, (y = 0 ∨ y = π) ∧ ∃ x : ℝ → ℝ, Continuous x ∧ Function.Injective x ∧
        Tendsto x atTop atBot ∧ ∀ s, φ (M (x s + y * Complex.I)) = (e s - p)⁻¹ := by
    intro e hec hei hes hep he0 het
    set w : ℝ → ℂ := fun s => φi (e s - p)⁻¹ with hw
    have hTc : Continuous fun s => (e s - p)⁻¹ := (hec.sub continuous_const).inv₀ fun s => sub_ne_zero.2 (hep s)
    have hws : ∀ s, w s ∈ sphere (0 : ℂ) 1 ∧ φ (w s) = (e s - p)⁻¹ := fun s => by
      obtain ⟨v, hv, h⟩ := hes s
      simp only [hw]
      rw [← h, hφil v (sphere_subset_closedBall hv)]; exact ⟨hv, rfl⟩
    have hwc : Continuous w := hφic.comp_continuous hTc fun s => image_mono sphere_subset_closedBall (hes s)
    have hwa : ∀ s, w s ≠ a := fun s h => by
      have := (hws s).2; rw [h, hφa] at this; exact inv_ne_zero (sub_ne_zero.2 (hep s)) this.symm
    have hwb : ∀ s, w s ≠ b := fun s h => by
      have := (hws s).2; rw [h, hφb', inv_inj, sub_left_inj] at this; exact he0 s this.symm
    have hwn : ∀ s, ‖w s‖ = 1 := fun s => mem_sphere_zero_iff_norm.1 (hws s).1
    set Q : ℝ → ℂ := fun s => ((starRingEnd ℂ) (root a b) * w s - root a b * b) / (w s - b) with hQ
    have hQc : Continuous Q := ((continuous_const.mul hwc).sub continuous_const).div (hwc.sub continuous_const) fun s => sub_ne_zero.2 (hwb s)
    have hQ0 : ∀ s, Q s ≠ 0 := fun s => (quot_spec ha' hb' hab (hwb s) (hwa s)).1
    have hMN : ∀ s, M (Complex.log (Q s)) = w s ∧ Complex.log (Q s) ∈ Sb := fun s => mob_bom ha' hb' hab (hwn s).le (hwb s) (hwa s)
    have hed : ∀ s, (Complex.log (Q s)).im = 0 ∨ (Complex.log (Q s)).im = π := fun s =>
      edge_cases (hMN s).2 (hmemS _ (hMN s).2 (by rw [(hMN s).1]; exact hwn s))
    have hxc : Continuous fun s => (Complex.log (Q s)).re := by
      simp only [Complex.log_re]; exact hQc.norm.log fun s => norm_ne_zero_iff.2 (hQ0 s)
    have hre : ∀ s, (Q s).re ≠ 0 := fun s h => by
      have h1 : (Q s).im = 0 := by
        rcases hed s with h2 | h2 <;> rw [Complex.log_im] at h2
        · exact (Complex.arg_eq_zero_iff.1 h2).2
        · exact (Complex.arg_eq_pi_iff.1 h2).2
      exact hQ0 s (Complex.ext h h1)
    obtain ⟨y, hy, hyc⟩ : ∃ y : ℝ, (y = 0 ∨ y = π) ∧ ∀ s, (Complex.log (Q s)).im = y := by
      have hsgn : (∀ s, 0 < (Q s).re) ∨ ∀ s, (Q s).re < 0 := by
        by_contra! h
        obtain ⟨⟨s, hs⟩, t, ht⟩ := h
        obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge (Complex.continuous_re.comp hQc) ⟨s, hs⟩ ⟨t, ht⟩
        exact hre r hr
      rcases hsgn with h | h
      · refine ⟨0, Or.inl rfl, fun s => (hed s).resolve_right fun h2 => ?_⟩
        rw [Complex.log_im] at h2; exact absurd (Complex.arg_eq_pi_iff.1 h2).1 (not_lt.2 (h s).le)
      · refine ⟨π, Or.inr rfl, fun s => (hed s).resolve_left fun h2 => ?_⟩
        rw [Complex.log_im] at h2; exact absurd (Complex.arg_eq_zero_iff.1 h2).1 (not_le.2 (h s))
    have hz : ∀ s, (((Complex.log (Q s)).re : ℝ) : ℂ) + y * Complex.I = Complex.log (Q s) := fun s => by
      rw [← hyc s]; exact Complex.re_add_im _
    have hval : ∀ s, φ (M (((Complex.log (Q s)).re : ℝ) + y * Complex.I)) = (e s - p)⁻¹ := fun s => by
      rw [hz s, (hMN s).1, (hws s).2]
    refine ⟨y, hy, _, hxc, fun s t h => hei ?_, ?_, hval⟩
    · have h1 := hval s
      simp only at h
      rw [h, hval t, inv_inj, sub_left_inj] at h1
      exact h1.symm
    · -- the end
      have h1 : Tendsto (fun s => (e s - p)⁻¹) atTop (𝓝 0) := tendsto_inv₀_cobounded.comp ((tendsto_sub_const_cobounded p).comp het)
      have h2 : Tendsto w atTop (𝓝 a) := by
        have h3 := hφic (φ a) (mem_image_of_mem φ aS)
        rw [ContinuousWithinAt, hφil a aS, hφa] at h3
        exact h3.comp (tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall fun s => image_mono sphere_subset_closedBall (hes s)⟩)
      have h3 : Tendsto Q atTop (𝓝 0) := by
        have h := ((h2.const_mul ((starRingEnd ℂ) (root a b))).sub_const (root a b * b)).div (h2.sub_const b) (sub_ne_zero.2 hab)
        rwa [conj_root_mul ha' hb' hab, sub_self, zero_div] at h
      simp only [Complex.log_re]
      exact Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨by simpa using h3.norm,
        Eventually.of_forall fun s => norm_pos_iff.2 (hQ0 s)⟩)
  have ec : Continuous (hf L) := by unfold hf; exact (hL.cont.div_const 2).cexp
  have ei : Function.Injective (hf L) := fun s t h => hinj (by simp only [← hf_sq, h])
  have e0 : ∀ t, hf L t ≠ 0 := fun t => Complex.exp_ne_zero _
  have ehi : Tendsto (hf L) atTop (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    have en : ∀ t, ‖hf L t‖ = Real.exp ((L t).re / 2) := fun t => by rw [hf, Complex.norm_exp]; simp
    simp only [en]
    exact Real.tendsto_exp_atTop.comp (hL.hi.atTop_div_const two_pos)
  obtain ⟨y₁, hy₁, u₁, c₁, i₁, t₁, v₁⟩ := wall (hf L) ec ei (fun s => by rw [hφs]; exact Or.inr (Or.inl ⟨s, rfl⟩)) (fun t => (hpE t).1) e0 ehi
  obtain ⟨y₂, hy₂, u₂, c₂, i₂, t₂, v₂⟩ := wall (fun t => -hf L t) ec.neg (neg_injective.comp ei)
    (fun s => by rw [hφs]; exact Or.inr (Or.inr ⟨s, rfl⟩)) (fun t => (hpE t).2) (fun t => neg_ne_zero.2 (e0 t)) (tendsto_neg_cobounded.comp ehi)
  have hbS : ∀ (x y : ℝ), (y = 0 ∨ y = π) → ((x : ℂ) + y * Complex.I) ∈ Sb := fun x y hy => by
    rcases hy with rfl | rfl <;> simp [Sb, Real.pi_pos.le]
  have hbM : ∀ (x y : ℝ), (y = 0 ∨ y = π) → ‖M ((x : ℂ) + y * Complex.I)‖ = 1 := fun x y hy => norm_mob_eq ha' hb' hab (by
    rw [Complex.exp_im]; rcases hy with rfl | rfl <;> simp)
  have hMi : ∀ z ∈ Sb, ∀ z' ∈ Sb, φ (M z) = φ (M z') → z = z' := fun z hz z' hz' h => by
    have h1 := hφi (hMcl z hz) (hMcl z' hz') h
    rw [← bom_mob ha' hb' hab hz, ← bom_mob ha' hb' hab hz']; exact congrArg (bom a b) h1
  have hcov : ∀ (x y : ℝ), (y = 0 ∨ y = π) → (∃ s, u₁ s = x ∧ y₁ = y) ∨ ∃ s, u₂ s = x ∧ y₂ = y := by
    intro x y hy
    have h1 : φ (M ((x : ℂ) + y * Complex.I)) ∈ φ '' sphere 0 1 := mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 (hbM x y hy))
    have h2 := hbS x y hy
    have key : ∀ (x' y' : ℝ), (y' = 0 ∨ y' = π) → φ (M ((x : ℂ) + y * Complex.I)) = φ (M ((x' : ℂ) + y' * Complex.I)) → x' = x ∧ y' = y := by
      intro x' y' hy' h
      have h3 := hMi _ h2 _ (hbS x' y' hy') h
      have h4 := congrArg Complex.re h3
      have h5 := congrArg Complex.im h3
      simp at h4 h5
      exact ⟨h4.symm, h5.symm⟩
    rw [hφs] at h1
    rcases h1 with (h1 | h1) | (⟨s, h1⟩ | ⟨s, h1⟩)
    · exact absurd (hφi (hMcl _ h2) bS (h1.trans hφb'.symm)) (mob_ne ha' hb' hab h2).2
    · exact absurd (hφi (hMcl _ h2) aS (h1.trans hφa.symm)) (mob_ne ha' hb' hab h2).1
    · exact Or.inl ⟨s, key _ _ hy₁ (h1.symm.trans (v₁ s).symm)⟩
    · exact Or.inr ⟨s, key _ _ hy₂ (h1.symm.trans (v₂ s).symm)⟩
  have hbdry : ∀ (e : ℝ → ℂ) (u : ℝ → ℝ) (y : ℝ), (y = 0 ∨ y = π) → (∀ s, φ (M (u s + y * Complex.I)) = (e s - p)⁻¹) →
      (∀ s, e s ^ 2 = Complex.exp (L s)) → ∀ s, Tendsto ψ (edge (u s) y) (𝓝 (Complex.exp (L s))⁻¹) := by
    intro e u y hy hv he s
    have h1 := hψc _ (hbS (u s) y hy)
    have h2 : ψ (u s + y * Complex.I) = (Complex.exp (L s))⁻¹ := by
      simp only [hψ, hκ]; rw [hv s, inv_inv, add_sub_cancel, he s]
    rw [ContinuousWithinAt, h2] at h1
    exact h1.mono_left (edge_le _ _)
  have hpi : (0 : ℝ) ≠ π := Real.pi_pos.ne
  have b₁ := hbdry (hf L) u₁ y₁ hy₁ v₁ hf_sq
  have b₂ := hbdry (fun t => -hf L t) u₂ y₂ hy₂ v₂ fun s => by rw [neg_sq, hf_sq]
  have hends : ∃ x₁ x₂, Descends x₁ ∧ Descends x₂ ∧ (∀ s, Tendsto ψ (edge (x₁ s) 0) (𝓝 (Complex.exp (L s))⁻¹)) ∧
      ∀ s, Tendsto ψ (edge (x₂ s) π) (𝓝 (Complex.exp (L s))⁻¹) := by
    rcases hy₁ with rfl | rfl <;> rcases hy₂ with rfl | rfl
    · rcases hcov 0 π (Or.inr rfl) with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact absurd h hpi
    · refine ⟨u₁, u₂, descends_of c₁ i₁ (fun x => ?_) t₁, descends_of c₂ i₂ (fun x => ?_) t₂, b₁, b₂⟩
      · rcases hcov x 0 (Or.inl rfl) with ⟨s, h, _⟩ | ⟨_, _, h⟩
        · exact ⟨s, h⟩
        · exact absurd h.symm hpi
      · rcases hcov x π (Or.inr rfl) with ⟨_, _, h⟩ | ⟨s, h, _⟩
        · exact absurd h hpi
        · exact ⟨s, h⟩
    · refine ⟨u₂, u₁, descends_of c₂ i₂ (fun x => ?_) t₂, descends_of c₁ i₁ (fun x => ?_) t₁, b₂, b₁⟩
      · rcases hcov x 0 (Or.inl rfl) with ⟨_, _, h⟩ | ⟨s, h, _⟩
        · exact absurd h.symm hpi
        · exact ⟨s, h⟩
      · rcases hcov x π (Or.inr rfl) with ⟨s, h, _⟩ | ⟨_, _, h⟩
        · exact ⟨s, h⟩
        · exact absurd h hpi
    · rcases hcov 0 0 (Or.inl rfl) with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact absurd h.symm hpi
  obtain ⟨x₁, x₂, d₁, d₂, l₁, l₂⟩ := hends
  -- the limits at the marks, inside the disk
  have hφat : ∀ {X : Type} {l : Filter X} {f : X → ℂ} {c : ℂ}, c ∈ closedBall (0 : ℂ) 1 → Tendsto f l (𝓝 c) →
      (∀ᶠ x in l, f x ∈ closedBall (0 : ℂ) 1) → Tendsto (fun x => φ (f x)) l (𝓝 (φ c)) := fun hc hf hm =>
    (hφc _ hc).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hf, hm⟩)
  have hφiat : ∀ {X : Type} {l : Filter X} {f : X → ℂ} {c : ℂ}, c ∈ closedBall (0 : ℂ) 1 → Tendsto f l (𝓝 (φ c)) →
      (∀ᶠ x in l, f x ∈ φ '' closedBall 0 1) → Tendsto (fun x => φi (f x)) l (𝓝 c) := fun {_ _ _ c} hc hf hm => by
    have h3 := hφic (φ c) (mem_image_of_mem φ hc)
    rw [ContinuousWithinAt, hφil c hc] at h3
    exact h3.comp (tendsto_nhdsWithin_iff.2 ⟨hf, hm⟩)
  refine ⟨ψ, g, x₁, x₂, ⟨?_, hbij, ?_, ?_, hinv, ?_, ?_, d₁, d₂, l₁, l₂⟩⟩
  · have h1 : DifferentiableOn ℂ (fun z => φ (M z)) S := hφd.comp (mob_diff ha' hb' hab) hMS.mapsTo
    exact (((differentiableOn_const p).add (h1.inv fun z hz => hφ0 _ (hMcl z (S_sub hz)) (mob_ne ha' hb' hab (S_sub hz)).1)).pow 2).inv
      fun z hz => pow_ne_zero 2 (hκ0 z (S_sub hz))
  · have h1 := hφat aS (mob_neg ha' hb' hab) (by filter_upwards [mem_endNeg] with z hz using hMcl z (S_sub hz))
    rw [hφa] at h1
    have h2 : Tendsto (fun z => (φ (M z))⁻¹) endNeg (Bornology.cobounded ℂ) := by
      refine tendsto_inv₀_nhdsNE_zero.comp (tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩)
      filter_upwards [mem_endNeg] with z hz using hφ0 _ (hMcl z (S_sub hz)) (mob_ne ha' hb' hab (S_sub hz)).1
    have h3 : Tendsto κ endNeg (Bornology.cobounded ℂ) := (tendsto_const_add_cobounded p).comp h2
    have h4 : Tendsto (fun z => ((κ z)⁻¹) ^ 2) endNeg (𝓝 (0 ^ 2)) := (tendsto_inv₀_cobounded.comp h3).pow 2
    rw [zero_pow two_ne_zero] at h4
    exact h4.congr fun z => by simp [hψ]
  · have h1 := hφat bS (mob_pos ha' hb' hab) (by filter_upwards [mem_endPos] with z hz using hMcl z (S_sub hz))
    rw [hφb'] at h1
    have h2 : Tendsto (fun z => κ z ^ 2) endPos (𝓝 ((p + ((0 - p)⁻¹)⁻¹) ^ 2)) :=
      (tendsto_const_nhds.add (h1.inv₀ (inv_ne_zero (sub_ne_zero.2 hp0.symm)))).pow 2
    rw [inv_inv, zero_sub, add_neg_cancel, zero_pow two_ne_zero] at h2
    rw [← Metric.cobounded_eq_cocompact]
    refine tendsto_inv₀_nhdsNE_zero.comp (tendsto_nhdsWithin_iff.2 ⟨h2, ?_⟩)
    filter_upwards [mem_endPos] with z hz using pow_ne_zero 2 (hκ0 z (S_sub hz))
  · have hmem : X ∈ 𝓝 (0 : ℂ) ⊓ 𝓟 X := mem_inf_of_right (mem_principal_self X)
    have h1 : Tendsto ρ (𝓝 0 ⊓ 𝓟 X) (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      have h2 : Tendsto (fun y : ℂ => √(‖y‖⁻¹)) (𝓝 0 ⊓ 𝓟 X) atTop := by
        refine Real.tendsto_sqrt_atTop.comp (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))
        · have := (continuous_norm (E := ℂ)).tendsto 0
          rw [norm_zero] at this; exact this.mono_left inf_le_left
        · filter_upwards [hmem] with y hy using norm_pos_iff.2 hy.1
      refine h2.congr' ?_
      filter_upwards [hmem] with y hy using (hρn y hy).symm
    have h2 : Tendsto (fun y => (ρ y - p)⁻¹) (𝓝 0 ⊓ 𝓟 X) (𝓝 (φ a)) := by
      rw [hφa]; exact tendsto_inv₀_cobounded.comp ((tendsto_sub_const_cobounded p).comp h1)
    refine bom_neg ha' hb' hab (hφiat aS h2 ?_) ?_
    · filter_upwards [hmem] with y hy using ⟨_, ball_subset_closedBall (hgw y hy).1, (hgw y hy).2⟩
    · filter_upwards [hmem] with y hy using mem_ball_zero_iff.1 (hgw y hy).1
  · have hmem : X ∈ cocompact ℂ ⊓ 𝓟 X := mem_inf_of_right (mem_principal_self X)
    have h1 : Tendsto ρ (cocompact ℂ ⊓ 𝓟 X) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h2 : Tendsto (fun y : ℂ => √(‖y‖⁻¹)) (cocompact ℂ ⊓ 𝓟 X) (𝓝 √0) :=
        (Real.continuous_sqrt.tendsto 0).comp (tendsto_inv_atTop_zero.comp ((tendsto_norm_cocompact_atTop (E := ℂ)).mono_left inf_le_left))
      rw [Real.sqrt_zero] at h2
      refine h2.congr' ?_
      filter_upwards [hmem] with y hy using (hρn y hy).symm
    have h2 : Tendsto (fun y => (ρ y - p)⁻¹) (cocompact ℂ ⊓ 𝓟 X) (𝓝 (φ b)) := by
      rw [hφb']; exact (h1.sub_const p).inv₀ (sub_ne_zero.2 hp0.symm)
    refine bom_pos ha' hb' hab (hφiat bS h2 ?_) ?_
    · filter_upwards [hmem] with y hy using ⟨_, ball_subset_closedBall (hgw y hy).1, (hgw y hy).2⟩
    · filter_upwards [hmem] with y hy using mem_ball_zero_iff.1 (hgw y hy).1

end MoT.S08G
