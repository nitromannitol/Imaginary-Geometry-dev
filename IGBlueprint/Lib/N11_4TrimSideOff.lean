import IGBlueprint.Lib.N11_4TrimSideStmt
import IGBlueprint.Lib.N11_4StageChart

/-!
# Node 11.4: behind the gate the side is off the capped part

The gate seen from the side is a crosscut of the half-plane whose outer component holds the tip and the front of the gate, hence the whole
preimage of the capped part.  A boundary point of the alternative chord behind the gate which is in the closure of the capped part and is taken
once is then joined to the tip in the half-plane off the crosscut, which two arcs with alternating ends on the line forbid.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4

open MeasureTheory Set Filter Topology Complex Metric
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

variable {J₀ J₁ : Junction} {κ : Shape} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}
  {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph} {x₀ x : MidChord}
  {R : MidRec → Curve} {Φ : MidRec → SphereMap} {s : Side} {i : Fin 2} {g : Gate} {y e₁ e₂ rc : ℝ}

/-- Behind the gate the side is off the closure of the capped part.  `hV`: the chart covers the capped part.  `one` is the single preimage of
a boundary point off the crossing. -/
theorem side_off_cap_of_cover (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ) (hκ₁ : J₁.allows κ) (hroom : J₀.LabelRoom κ)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x)
    (sg : SideGate J₀ J₁ κ phys Φ x s i g y e₁ e₂) (h₁ : e₁ ≤ rc)
    (hV : capPart J₀ J₁ κ phys x ⊆ midF J₁ κ Φ (trim J₀ J₁ κ x) '' half)
    (one : ∀ r, rc < r → r < e₂ → midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ closure (capPart J₀ J₁ κ phys x) →
      ∀ v ∈ closure half, midF J₁ κ Φ (trim J₀ J₁ κ x) v = midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) →
        v = realPt (s.sign * r)) :
    ∀ r, rc < r → r < e₂ → midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∉ closure (capPart J₀ J₁ κ phys x) := by
  intro r hr hre hcl
  have one' := one r hr hre hcl
  have er : e₁ < r := h₁.trans_lt hr
  have r0 : 0 < r := sg.pos.trans er
  set z := trim J₀ J₁ κ x with hz
  set a := midF J₁ κ Φ z with ha
  -- the chart
  have nor := h.normal x ok hs
  have ext := nor.1
  set f := Φ z with hf
  have finj : InjOn f half := ext.1.2.2.1.injOn
  have fcont : ContinuousOn f (closure half) := ext.2
  have fopen : ∀ U : Set Sph, U ⊆ half → IsOpen U → IsOpen (f '' U) := fun U =>
    isOpen_image_uniform ext (trimU_subset _ _ _ _ _ _)
  set c := Real.exp (-midS J₁ κ z) with hc
  have c0 : 0 < c := Real.exp_pos _
  have aeq : ∀ p, a p = dilation c (f p) := fun _ => rfl
  have dinv : ∀ (u v : ℝ), u * v = 1 → ∀ p : Sph, dilation u (dilation v p) = p := by
    intro u v huv p
    induction p using OnePoint.rec with
    | infty => rfl
    | coe w =>
      change pt ((u : ℂ) * ((v : ℂ) * w)) = pt w
      rw [← mul_assoc, ← Complex.ofReal_mul, huv, Complex.ofReal_one, one_mul]
  have dinj : Function.Injective (dilation c) :=
    Function.LeftInverse.injective (dinv c⁻¹ c (inv_mul_cancel₀ c0.ne'))
  have ainj : InjOn a half := fun p hp q hq e => finj hp hq (dinj e)
  have acont : ContinuousOn a (closure half) :=
    (N17_2Rev.continuous_dilation c0).comp_continuousOn fcont
  have aopen : ∀ U : Set Sph, U ⊆ half → IsOpen U → IsOpen (a '' U) := by
    intro U hU Uo
    have e : a '' U = dilation c⁻¹ ⁻¹' (f '' U) := by
      have : a '' U = dilation c '' (f '' U) := (image_image (dilation c) f U).symm
      rw [this]
      exact congrFun (image_eq_preimage_of_inverse (dinv c⁻¹ c (inv_mul_cancel₀ c0.ne'))
        (dinv c c⁻¹ (mul_inv_cancel₀ c0.ne'))) _
    rw [e]
    exact (fopen U hU Uo).preimage (N17_2Rev.continuous_dilation (inv_pos.2 c0))
  have hhalf : IsOpen (half : Set Sph) := N17_2Far.isOpen_half
  -- the preimage of the capped part is connected
  set cap := capPart J₀ J₁ κ phys x with hcap
  set D : Set Sph := half ∩ a ⁻¹' cap with hD
  have Dpre : IsPreconnected D := by
    have capPre : IsPreconnected cap := isPreconnected_connectedComponentIn
    have k : IsPreconnected ((half.restrict a) ⁻¹' cap) := by
      refine capPre.preimage_of_isOpenMap (fun p q e => Subtype.ext (ainj p.2 q.2 e)) (fun U Uo => ?_) ?_
      · have : half.restrict a '' U = a '' (Subtype.val '' U) := (image_image a Subtype.val U).symm
        rw [this]
        exact aopen _ (Subtype.coe_image_subset _ _) (hhalf.isOpenMap_subtype_val _ Uo)
      · intro q hq
        obtain ⟨p, hp, e⟩ := hV hq
        exact ⟨⟨p, hp⟩, e⟩
    have := k.image _ continuous_subtype_val.continuousOn
    have e : D = Subtype.val '' ((half.restrict a) ⁻¹' cap) := by
      ext p
      constructor
      · rintro ⟨hp, hc'⟩
        exact ⟨⟨p, hp⟩, hc', rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q.2, hq⟩
    rwa [e]
  -- the crosscut
  have onW : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * I ∈ withRails := by
    intro t ht
    refine ⟨?_, ?_⟩
    · simp
    · simpa using ht
  have trW : transverse = (fun t : ℝ => (t : ℂ) * I) '' Icc 0 1 := by
    ext w
    constructor
    · rintro ⟨⟨-, him⟩, hre0⟩
      refine ⟨w.im, him, ?_⟩
      apply Complex.ext <;> simp [hre0]
    · rintro ⟨t, ht, rfl⟩
      exact ⟨onW t ht, by simp⟩
  set K : Set Sph := g '' transverse with hK
  have gtc : ContinuousOn (fun t : ℝ => g ((t : ℂ) * I)) (Icc 0 1) :=
    sg.cont.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn onW
  have Kc : IsClosed K := by
    have e : K = (fun t : ℝ => g ((t : ℂ) * I)) '' Icc 0 1 := by rw [hK, trW, image_image]
    rw [e]
    exact (isCompact_Icc.image_of_continuousOn gtc).isClosed
  -- its ends and its inner points
  have yc : y = 0 ∨ y = 1 := sg.end01
  set τ : ℝ → ℝ := fun t => if y = 0 then t else 1 - t with hτ
  have τI : ∀ t ∈ Icc (0 : ℝ) 1, τ t ∈ Icc (0 : ℝ) 1 := by
    intro t ht
    rw [hτ]
    dsimp only
    split_ifs
    · exact ht
    · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have τc : Continuous τ := by
    rw [hτ]
    split_ifs <;> fun_prop
  have τ0 : ((τ 0 : ℝ) : ℂ) * I = ⟨0, y⟩ := by
    have : τ 0 = y := by
      rcases yc with e | e <;> simp [hτ, e]
    rw [this]
    apply Complex.ext <;> simp
  have τ1 : ((τ 1 : ℝ) : ℂ) * I = ⟨0, 1 - y⟩ := by
    have : τ 1 = 1 - y := by
      rcases yc with e | e <;> simp [hτ, e]
    rw [this]
    apply Complex.ext <;> simp
  have inner : ∀ t ∈ Ioo (0 : ℝ) 1, g ((t : ℂ) * I) ∈ half := by
    intro t ht
    refine sg.maps ⟨by simp, ?_⟩
    simpa using ht
  have ends : g ⟨0, y⟩ = pt ((s.sign * e₁ : ℝ) : ℂ) ∧ g ⟨0, 1 - y⟩ = pt ((s.sign * e₂ : ℝ) : ℂ) :=
    ⟨sg.first, sg.last⟩
  have fin : ∀ t ∈ Icc (0 : ℝ) 1, ∃ v : ℂ, g (((τ t : ℝ) : ℂ) * I) = pt v ∧ 0 ≤ v.im ∧
      (t ∈ Ioo (0 : ℝ) 1 → 0 < v.im) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · refine ⟨_, by rw [← h0, τ0, ends.1], by simp, fun k => absurd h0 k.1.ne⟩
    rcases eq_or_lt_of_le ht.2 with h1' | h1'
    · refine ⟨_, by rw [h1', τ1, ends.2], by simp, fun k => absurd h1' k.2.ne⟩
    have τo : τ t ∈ Ioo (0 : ℝ) 1 := by
      rw [hτ]
      dsimp only
      split_ifs
      · exact ⟨h0, h1'⟩
      · exact ⟨by linarith, by linarith⟩
    obtain ⟨v, hv, e⟩ := inner _ τo
    change 0 < v.im at hv
    exact ⟨v, e.symm, hv.le, fun _ => hv⟩
  set d : ℝ → ℂ := fun t => value (g (((τ t : ℝ) : ℂ) * I)) with hd
  have dpt : ∀ t ∈ Icc (0 : ℝ) 1, pt (d t) = g (((τ t : ℝ) : ℂ) * I) ∧ 0 ≤ (d t).im ∧
      (t ∈ Ioo (0 : ℝ) 1 → 0 < (d t).im) := by
    intro t ht
    obtain ⟨v, e, v0, v1⟩ := fin t ht
    have : d t = v := by
      change value (g (((τ t : ℝ) : ℂ) * I)) = v
      rw [e]
      rfl
    rw [this]
    exact ⟨e.symm, v0, v1⟩
  have dcont : ContinuousOn d (Icc 0 1) := by
    refine (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff).2 ?_
    have c' : ContinuousOn (fun t => g (((τ t : ℝ) : ℂ) * I)) (Icc 0 1) := gtc.comp τc.continuousOn τI
    exact c'.congr fun t ht => (dpt t ht).1
  have inK : ∀ t ∈ Icc (0 : ℝ) 1, pt (d t) ∈ K := by
    intro t ht
    rw [(dpt t ht).1]
    refine mem_image_of_mem _ ?_
    rw [trW]
    exact ⟨_, τI t ht, rfl⟩
  have d0 : d 0 = ((s.sign * e₁ : ℝ) : ℂ) := by
    change value (g (((τ 0 : ℝ) : ℂ) * I)) = _
    rw [τ0, ends.1]
    rfl
  have d1 : d 1 = ((s.sign * e₂ : ℝ) : ℂ) := by
    change value (g (((τ 1 : ℝ) : ℂ) * I)) = _
    rw [τ1, ends.2]
    rfl
  -- points of the line off the crosscut
  have sgn : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
  have offK : ∀ u : ℝ, u ≠ s.sign * e₁ → u ≠ s.sign * e₂ → pt (u : ℂ) ∉ K := by
    intro u h1' h2' hu
    rw [hK, trW] at hu
    obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := hu
    have e' : g ((t : ℂ) * I) = pt (u : ℂ) := e
    by_cases h0 : t = 0 ∨ t = 1
    · have ty : (t : ℂ) * I = ⟨0, y⟩ ∨ (t : ℂ) * I = ⟨0, 1 - y⟩ := by
        have m : ∀ w : ℝ, t = w → (t : ℂ) * I = ⟨0, w⟩ := by
          intro w hw
          rw [hw]
          apply Complex.ext <;> simp
        rcases h0 with h0 | h0 <;> rcases yc with hy | hy
        · exact Or.inl (m y (by rw [h0, hy]))
        · exact Or.inr (m (1 - y) (by rw [h0, hy, sub_self]))
        · exact Or.inr (m (1 - y) (by rw [h0, hy, sub_zero]))
        · exact Or.inl (m y (by rw [h0, hy]))
      rcases ty with k | k <;> rw [k] at e'
      · rw [ends.1] at e'
        exact h1' (Complex.ofReal_injective (OnePoint.coe_injective e')).symm
      · rw [ends.2] at e'
        exact h2' (Complex.ofReal_injective (OnePoint.coe_injective e')).symm
    · push Not at h0
      obtain ⟨v, hv, ev⟩ := inner t ⟨lt_of_le_of_ne ht.1 (Ne.symm h0.1), lt_of_le_of_ne ht.2 h0.2⟩
      change 0 < v.im at hv
      rw [e'] at ev
      rw [OnePoint.coe_injective ev, Complex.ofReal_im] at hv
      exact lt_irrefl _ hv
  have sne : ∀ u v : ℝ, u ≠ v → s.sign * u ≠ s.sign * v := by
    intro u v huv k
    have := congrArg (fun t => s.sign * t) k
    simp only [← mul_assoc, sgn, one_mul] at this
    exact huv this
  have q0K : pt (((0 : ℝ)) : ℂ) ∉ K := by
    refine offK 0 ?_ ?_
    · have := sne 0 e₁ sg.pos.ne
      rwa [mul_zero] at this
    · have := sne 0 e₂ (sg.pos.trans sg.lt).ne
      rwa [mul_zero] at this
  have qrK : pt ((s.sign * r : ℝ) : ℂ) ∉ K := offK _ (sne _ _ er.ne') (sne _ _ hre.ne)
  -- discs about them
  have disc : ∀ (u : ℂ) (O : Set Sph), IsOpen O → pt u ∈ O → ∃ δ > 0, ∀ v ∈ ball u δ, pt v ∈ O := by
    intro u O Oo hu
    obtain ⟨δ, δ0, hδ⟩ := Metric.isOpen_iff.1 (Oo.preimage OnePoint.continuous_coe) u hu
    exact ⟨δ, δ0, hδ⟩
  obtain ⟨C, Cpre, Ch, Cdis, Cg, Ctip⟩ := sg.base
  obtain ⟨O₀, O₀o, O₀0, hO₀⟩ := mem_nhdsWithin.1 (show C ∈ 𝓝[half] (pt 0) from Ctip)
  obtain ⟨δ₀, δ₀0, hδ₀⟩ := disc (((0 : ℝ)) : ℂ) (O₀ ∩ Kᶜ) (O₀o.inter Kc.isOpen_compl) ⟨by simpa using O₀0, q0K⟩
  obtain ⟨δ₁, δ₁0, hδ₁⟩ := disc ((s.sign * r : ℝ) : ℂ) Kᶜ Kc.isOpen_compl qrK
  -- the front of the gate
  set w₀ : ℂ := ⟨-2, 1 / 2⟩ with hw₀
  have w₀r : w₀ ∈ rect := ⟨by rw [hw₀]; norm_num, by rw [hw₀]; constructor <;> norm_num⟩
  have w₀W : w₀ ∈ withRails := ⟨w₀r.1, Ioo_subset_Icc_self w₀r.2⟩
  have gD : g w₀ ∈ D := by
    refine ⟨sg.maps w₀r, ?_⟩
    change a (g w₀) ∈ cap
    have k := sg.pic w₀ w₀W
    change a (g w₀) = _ at k
    rw [k]
    exact sg.front w₀ w₀r (by rw [hw₀]; norm_num)
  have capK : ∀ p ∈ D, p ∉ K := by
    rintro p ⟨-, hp⟩ ⟨w, hw, rfl⟩
    have k := (connectedComponentIn_subset _ _ hp).2
    refine k (Or.inl (mem_iUnion.2 ⟨i, w, hw, ?_⟩))
    exact (sg.pic w hw.1).symm
  -- a point of the preimage near the end of the side
  set q := realPt (s.sign * r) with hq
  have qcl : q ∈ closure half := Lib.N4_5.pt_mem_closure_half (by simp)
  set N : Set Sph := OnePoint.some '' ball ((s.sign * r : ℝ) : ℂ) δ₁ with hN
  have No : IsOpen N := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have qN : q ∈ N := mem_image_of_mem _ (mem_ball_self δ₁0)
  have near : ∃ p ∈ D, p ∈ N := by
    have Ec : IsCompact (closure half \ N) := (isClosed_closure.sdiff No).isCompact
    have aE : IsClosed (a '' (closure half \ N)) := (Ec.image_of_continuousOn (acont.mono sdiff_subset)).isClosed
    have out : a q ∉ a '' (closure half \ N) := by
      rintro ⟨v, ⟨hv, hvN⟩, e⟩
      exact hvN (one' v hv e ▸ qN)
    obtain ⟨p, pa, pc⟩ := mem_closure_iff.1 hcl _ aE.isOpen_compl out
    obtain ⟨v, hv, e⟩ := hV pc
    refine ⟨v, ⟨hv, ?_⟩, ?_⟩
    · change a v ∈ cap
      rwa [e]
    · by_contra c'
      exact pa ⟨v, ⟨subset_closure hv, c'⟩, e⟩
  obtain ⟨p₁, p₁D, p₁N⟩ := near
  -- the path
  set V : Set ℂ := {v | 0 < v.im ∧ pt v ∉ K} with hVd
  have Vo : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_im).inter (Kc.isOpen_compl.preimage OnePoint.continuous_coe)
  set P : Set ℂ := OnePoint.some ⁻¹' (C ∪ D) with hP
  have CDh : C ∪ D ⊆ half := union_subset Ch inter_subset_left
  have CDpre : IsPreconnected (C ∪ D) := IsPreconnected.union (g w₀) Cg gD Cpre Dpre
  have Ppre : IsPreconnected P := by
    refine (OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image).1 ?_
    have e : OnePoint.some '' P = C ∪ D := by
      refine image_preimage_eq_of_subset fun p hp => ?_
      obtain ⟨v, -, rfl⟩ := CDh hp
      exact ⟨v, rfl⟩
    rwa [e]
  have PV : P ⊆ V := by
    intro v hv
    obtain ⟨u, hu, e⟩ := CDh hv
    change 0 < u.im at hu
    rw [OnePoint.coe_injective e] at hu
    refine ⟨hu, fun k => ?_⟩
    rcases hv with hv | hv
    · exact disjoint_left.1 Cdis hv k
    · exact capK _ hv k
  obtain ⟨v₀, -, ev₀⟩ := Ch Cg
  have v₀P : v₀ ∈ P := by
    change pt v₀ ∈ C ∪ D
    exact ev₀.symm ▸ Or.inl Cg
  set Ω := connectedComponentIn V v₀ with hΩ
  have PΩ : P ⊆ Ω := Ppre.subset_connectedComponentIn v₀P PV
  have Ωpc : IsPathConnected Ω :=
    ((Vo.connectedComponentIn).isConnected_iff_isPathConnected).1
      ⟨⟨_, PΩ v₀P⟩, isPreconnected_connectedComponentIn⟩
  -- the two half-discs
  have up : ∀ (u δ : ℝ), 0 < δ → ((u : ℂ) + (δ / 2 : ℝ) * I) ∈ ball (u : ℂ) δ ∧
      0 < ((u : ℂ) + (δ / 2 : ℝ) * I).im := by
    intro u δ δ0
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_of_nonneg (half_pos δ0).le]
      exact half_lt_self δ0
    · simpa using half_pos δ0
  set m₀ : ℂ := ((0 : ℝ) : ℂ) + (δ₀ / 2 : ℝ) * I with hm₀
  set m₁ : ℂ := ((s.sign * r : ℝ) : ℂ) + (δ₁ / 2 : ℝ) * I with hm₁
  have m₀Ω : m₀ ∈ Ω := by
    obtain ⟨hb, hi⟩ := up 0 δ₀ δ₀0
    refine PΩ (Or.inl (hO₀ ⟨(hδ₀ _ hb).1, ?_⟩))
    exact ⟨_, hi, rfl⟩
  have m₁Ω : m₁ ∈ Ω := by
    obtain ⟨hb, hi⟩ := up (s.sign * r) δ₁ δ₁0
    set H : Set ℂ := ball ((s.sign * r : ℝ) : ℂ) δ₁ ∩ {v | 0 < v.im} with hH
    have Hpre : IsPreconnected H := ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
    have HV : H ⊆ V := fun v hv => ⟨hv.2, hδ₁ v hv.1⟩
    obtain ⟨u, hu, eu⟩ := p₁N
    have uim : 0 < u.im := by
      obtain ⟨u', hu', e'⟩ := p₁D.1
      change 0 < u'.im at hu'
      rwa [OnePoint.coe_injective (e'.trans eu.symm)] at hu'
    have uΩ : u ∈ Ω := PΩ (show pt u ∈ C ∪ D by
      rw [show pt u = p₁ from eu]
      exact Or.inr p₁D)
    have k := Hpre.subset_connectedComponentIn (show u ∈ H from ⟨hu, uim⟩) HV ⟨hb, hi⟩
    rwa [← connectedComponentIn_eq uΩ] at k
  set G : Set ℂ := {v | 0 ≤ v.im ∧ pt v ∉ K} with hG
  have seg : ∀ (u δ : ℝ), 0 < δ → (∀ v ∈ ball (u : ℂ) δ, pt v ∉ K) →
      JoinedIn G (u : ℂ) ((u : ℂ) + (δ / 2 : ℝ) * I) := by
    intro u δ δ0 hb
    have j : JoinedIn (segment ℝ (u : ℂ) ((u : ℂ) + (δ / 2 : ℝ) * I)) (u : ℂ) ((u : ℂ) + (δ / 2 : ℝ) * I) :=
      ((convex_segment _ _).isPathConnected ⟨_, left_mem_segment ℝ _ _⟩).joinedIn _ (left_mem_segment ℝ _ _)
        _ (right_mem_segment ℝ _ _)
    refine j.mono fun v hv => ⟨?_, hb v ((convex_ball _ _).segment_subset (mem_ball_self δ0) (up u δ δ0).1 hv)⟩
    exact (convex_halfSpace_im_ge 0).segment_subset (show (0 : ℝ) ≤ (u : ℂ).im by simp) (up u δ δ0).2.le hv
  have j : JoinedIn G ((0 : ℝ) : ℂ) ((s.sign * r : ℝ) : ℂ) := by
    refine ((seg 0 δ₀ δ₀0 fun v hv => (hδ₀ v hv).2).trans ?_).trans (seg _ δ₁ δ₁0 hδ₁).symm
    refine (Ωpc.joinedIn _ m₀Ω _ m₁Ω).mono fun v hv => ?_
    have := connectedComponentIn_subset _ _ hv
    exact ⟨this.1.le, this.2⟩
  obtain ⟨γ, hγ⟩ := j
  -- two arcs with alternating ends
  set F : ℂ → ℂ := fun v => ⟨s.sign * v.re, v.im⟩ with hF
  have Fc : Continuous F := by
    have e : F = fun v : ℂ => (s.sign : ℂ) * (v.re : ℂ) + (v.im : ℂ) * I := by
      funext v
      apply Complex.ext <;> simp [hF]
    rw [e]
    fun_prop
  have Finj : Function.Injective F := by
    intro u v e
    have e1 := congrArg Complex.re e
    have e2 := congrArg Complex.im e
    refine Complex.ext ?_ e2
    by_contra c'
    exact sne _ _ c' e1
  have Freal : ∀ u : ℝ, F ((s.sign * u : ℝ) : ℂ) = (u : ℂ) := by
    intro u
    apply Complex.ext
    · change s.sign * (s.sign * u) = u
      rw [← mul_assoc, sgn, one_mul]
    · change (0 : ℝ) = 0
      rfl
  have γG : ∀ t ∈ Icc (0 : ℝ) 1, γ.extend t ∈ G := by
    intro t ht
    rw [γ.extend_apply ht]
    exact hγ _
  obtain ⟨t, ht, t', ht', e⟩ := half_cross_four (γ := fun t => F (γ.extend t)) (δ := fun t => F (d t))
    (x := 0) (y := r) (z := e₁) (w := e₂) (Fc.comp γ.continuous_extend).continuousOn (Fc.comp_continuousOn dcont)
    (fun t ht => (γG t ht).1) (fun t ht => (dpt t (Ioo_subset_Icc_self ht)).2.2 ht)
    (by
      change F (γ.extend 0) = _
      rw [γ.extend_zero]
      apply Complex.ext <;> simp [hF])
    (by
      change F (γ.extend 1) = _
      rw [γ.extend_one, Freal])
    (by
      change F (d 0) = _
      rw [d0, Freal])
    (by
      change F (d 1) = _
      rw [d1, Freal])
    sg.pos er hre
  have e' : γ.extend t = d t' := Finj e
  exact (γG t ht).2 (e' ▸ inK t' ht')

end IGBlueprint.Lib.N11_4
