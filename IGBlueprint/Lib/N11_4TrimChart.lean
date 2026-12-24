import IGBlueprint.Lib.N11_4TrimGeomParts
import IGBlueprint.Lib.N11_4TrimOrient
import IGBlueprint.Lib.N16_1FinMob

/-!
# Node 11.4: `ChartStep` for the shape `.redraw`

The pieces drawn from the box at the other end (the curve `R`, the piece of the gate side, the crossing) are arcs.  Each
of them meets what was there before in at most one point, after the part of `R` which is not seen from the base point is
left out; so they separate nothing (Janiszewski), and the three points of the chart are on the boundary of the region.
The chart is then moved by a Möbius map, and `launch_after` puts the first end on the positive side.

The clause `EndsAt` is not used: only the images of the three boundary points are fixed.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4

open Set Filter Topology Metric Complex QuantumZipper.CA.Topo
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4F
  IGBlueprint.Lib.N11_4BorelChart
open IGBlueprint.Lib.N16_1Fin
open scoped Real

namespace Choice

/-! ## Cutting along an arc -/

/-- An arc which meets a closed set holding the lower half plane at most once separates nothing off it. -/
theorem cut_joined {F : Set ℂ} (hF : IsClosed F) (low : ∀ z : ℂ, z.im ≤ 0 → z ∈ F) {γ : ℝ → ℂ}
    (hc : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1)) (him : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ (γ s).im)
    (meet : (γ '' Icc 0 1 ∩ F).Subsingleton) {a b : ℂ} (haF : a ∉ F) (hab : b ∈ connectedComponentIn Fᶜ a)
    (ha : a ∉ γ '' Icc 0 1) (hb : b ∉ γ '' Icc 0 1) : b ∈ connectedComponentIn (F ∪ γ '' Icc 0 1)ᶜ a := by
  set Φ : ℂ → ℂ := fun z => (z + I)⁻¹ with hΦ
  set Ψ : ℂ → ℂ := fun w => w⁻¹ - I with hΨ
  have ne : ∀ z : ℂ, 0 ≤ z.im → z + I ≠ 0 := fun z hz k => by
    have := congrArg Complex.im k
    simp at this
    linarith
  have ΨΦ : ∀ z, Ψ (Φ z) = z := fun z => by simp only [hΨ, hΦ, inv_inv, add_sub_cancel_right]
  have Φinj : ∀ z z', Φ z = Φ z' → z = z' := fun z z' e => by rw [← ΨΦ z, ← ΨΦ z', e]
  have Φc : ∀ z : ℂ, 0 ≤ z.im → ContinuousAt Φ z := fun z hz =>
    (continuousAt_id.add continuousAt_const).inv₀ (ne z hz)
  have dist2 : ∀ z : ℂ, 0 ≤ z.im → ‖Φ z - (-(I / 2))‖ = ‖z - I‖ / (2 * ‖z + I‖) := fun z hz => by
    have n := ne z hz
    have e : Φ z - (-(I / 2)) = I * (z - I) / (2 * (z + I)) := by
      simp only [hΦ]
      field_simp
      linear_combination (2 : ℂ) * I_sq
    rw [e, norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_two]
  have sq : ∀ z : ℂ, ‖z - I‖ ^ 2 = ‖z + I‖ ^ 2 - 4 * z.im := fun z => by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp
    ring
  have inB : ∀ z : ℂ, 0 ≤ z.im → Φ z ∈ closedBall (-(I / 2)) (1 / 2) := fun z hz => by
    have n := norm_pos_iff.2 (ne z hz)
    have le : ‖z - I‖ ≤ ‖z + I‖ := by
      nlinarith [sq z, norm_nonneg (z - I), norm_nonneg (z + I)]
    rw [mem_closedBall, dist_eq_norm, dist2 z hz, div_le_iff₀ (by positivity)]
    linarith
  set O : Set ℂ := Fᶜ with hO
  have Oo : IsOpen O := hF.isOpen_compl
  have Oim : ∀ z ∈ O, 0 < z.im := fun z hz => not_le.1 fun k => hz (low z k)
  have imO : Φ '' O = {w : ℂ | w ≠ 0} ∩ Ψ ⁻¹' O := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨inv_ne_zero (ne z (Oim z hz).le), show Ψ (Φ z) ∈ O by rwa [ΨΦ]⟩
    · rintro ⟨w0, hw⟩
      exact ⟨Ψ w, hw, by simp only [hΦ, hΨ, sub_add_cancel, inv_inv]⟩
  have imOo : IsOpen (Φ '' O) := by
    rw [imO]
    have : ContinuousOn Ψ {w : ℂ | w ≠ 0} := fun w hw => ((continuousAt_inv₀ hw).sub continuousAt_const).continuousWithinAt
    exact this.isOpen_inter_preimage isOpen_compl_singleton Oo
  set B : Set ℂ := closedBall (-(I / 2)) (1 / 2) \ Φ '' O with hB
  set A : Set ℂ := Φ '' (γ '' Icc 0 1) with hA
  have Bc : IsCompact B := (isCompact_closedBall _ _).diff imOo
  have Aim : ∀ z ∈ γ '' Icc 0 1, 0 ≤ z.im := by
    rintro z ⟨s, hs, rfl⟩
    exact him s hs
  have Ac : IsCompact A := (isCompact_Icc.image_of_continuousOn hc).image_of_continuousOn
    fun z hz => (Φc z (Aim z hz)).continuousWithinAt
  have AB : IsPreconnected (A ∩ B) := by
    refine Set.Subsingleton.isPreconnected ?_
    have sub : A ∩ B ⊆ Φ '' (γ '' Icc 0 1 ∩ F) := by
      rintro w ⟨⟨z, hz, rfl⟩, -, hw⟩
      exact ⟨z, ⟨hz, not_not.1 fun k => hw (mem_image_of_mem Φ k)⟩, rfl⟩
    exact (meet.image Φ).anti sub
  have aO : a ∈ O := haF
  have bO : b ∈ O := connectedComponentIn_subset _ _ hab
  have notA : ∀ z : ℂ, z ∈ O → z ∉ γ '' Icc 0 1 → Φ z ∉ A ∪ B := by
    rintro z zO zA (⟨z', hz', e⟩ | ⟨-, h⟩)
    · exact zA (Φinj _ _ e ▸ hz')
    · exact h (mem_image_of_mem Φ zO)
  have h1 : Φ b ∈ connectedComponentIn Aᶜ (Φ a) := by
    have cγ : ContinuousOn (fun s => Φ (γ s)) (Icc 0 1) := fun s hs =>
      (Φc _ (him s hs)).comp_continuousWithinAt (hc s hs)
    have e : (fun s => Φ (γ s)) '' Icc 0 1 = A := (image_image Φ γ _).symm
    have := arc_joined cγ (fun s hs t ht k => hi hs ht (Φinj _ _ k)) (a := Φ a) (b := Φ b)
      (by rw [e]; exact fun k => notA a aO ha (Or.inl k)) (by rw [e]; exact fun k => notA b bO hb (Or.inl k))
    rwa [e] at this
  have h2 : Φ b ∈ connectedComponentIn Bᶜ (Φ a) := by
    set C := connectedComponentIn O a with hC
    have CO : C ⊆ O := connectedComponentIn_subset _ _
    have pc : IsPreconnected (Φ '' C) := isPreconnected_connectedComponentIn.image _
      fun z hz => (Φc z (Oim z (CO hz)).le).continuousWithinAt
    refine pc.subset_connectedComponentIn (mem_image_of_mem Φ (mem_connectedComponentIn aO))
      ?_ (mem_image_of_mem Φ hab)
    rintro w ⟨z, hz, rfl⟩ k
    exact k.2 (mem_image_of_mem Φ (CO hz))
  have J := janiszewski Ac Bc AB (notA a aO ha) (notA b bO hb) h1 h2
  set V := connectedComponentIn (A ∪ B)ᶜ (Φ a) with hV
  have Vs : V ⊆ (A ∪ B)ᶜ := connectedComponentIn_subset _ _
  have aV : Φ a ∈ V := mem_connectedComponentIn (notA a aO ha)
  have VO : V ⊆ Φ '' O := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union imOo
      (isClosed_closedBall : IsClosed (closedBall (-(I / 2) : ℂ) (1 / 2))).isOpen_compl ?_ (fun w hw => ?_) ⟨Φ a, aV, mem_image_of_mem Φ aO⟩
    · refine disjoint_compl_right.mono_left ?_
      rintro w ⟨z, hz, rfl⟩
      exact inB z (Oim z hz).le
    · by_cases k : w ∈ closedBall (-(I / 2)) (1 / 2)
      · exact Or.inl (not_not.1 fun n => Vs hw (Or.inr ⟨k, n⟩))
      · exact Or.inr k
  have pc : IsPreconnected (Ψ '' V) := isPreconnected_connectedComponentIn.image _ fun w hw => by
    have : w ≠ 0 := by
      have := VO hw
      rw [imO] at this
      exact this.1
    exact ((continuousAt_inv₀ this).sub continuousAt_const).continuousWithinAt
  refine pc.subset_connectedComponentIn ⟨Φ a, aV, ΨΦ a⟩ ?_ ⟨Φ b, J, ΨΦ b⟩
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨z, zO, rfl⟩ := VO hw
  rw [ΨΦ]
  rintro (k | k)
  · exact zO k
  · exact Vs hw (Or.inl (mem_image_of_mem Φ k))

/-- An arc holds no disc. -/
theorem arc_dense {γ : ℝ → ℂ} (hc : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1)) :
    Dense (γ '' Icc 0 1)ᶜ := by
  refine interior_eq_empty_iff_dense_compl.1 (eq_empty_iff_forall_notMem.2 fun c hcm => ?_)
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 isOpen_interior c hcm
  have cγ : Continuous fun t : unitInterval => γ t := continuousOn_iff_continuous_restrict.1 hc
  have bij : Function.Bijective fun t : unitInterval => (⟨γ t, mem_image_of_mem γ t.2⟩ : γ '' Icc 0 1) := by
    refine ⟨fun s t h => Subtype.ext (hi s.2 t.2 (congrArg Subtype.val h)), ?_⟩
    rintro ⟨z, t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, rfl⟩
  set e := Equiv.ofBijective _ bij with he
  set h := Continuous.homeoOfEquivCompactToT2 (f := e) (cγ.subtype_mk _) with hh
  set q : ℝ → ℂ := fun θ => c + (r / 2 : ℝ) * exp (θ * I) with hq
  have qc : Continuous q := by rw [hq]; fun_prop
  have qm : ∀ θ, q θ ∈ γ '' Icc 0 1 := fun θ => by
    refine interior_subset (hr ?_)
    rw [mem_ball, dist_eq_norm]
    simp only [hq, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ r / 2)]
    linarith
  set p : ℝ → ℝ := fun θ => (h.symm ⟨q θ, qm θ⟩ : ℝ) with hp
  have pc : Continuous p := continuous_subtype_val.comp (h.symm.continuous.comp (qc.subtype_mk _))
  have back : ∀ θ, γ (p θ) = q θ := fun θ => congrArg Subtype.val (h.apply_symm_apply ⟨q θ, qm θ⟩)
  have per : p (2 * π) = p 0 := by
    have : q (2 * π) = q 0 := by simp [hq, Complex.exp_two_pi_mul_I]
    simp only [hp, this]
  set d : ℝ → ℝ := fun θ => p θ - p (θ + π) with hd
  have dc : Continuous d := pc.sub (pc.comp (continuous_id.add continuous_const))
  obtain ⟨θ, -, hθ⟩ : ∃ θ ∈ uIcc 0 π, d θ = 0 := by
    have e1 : d π = -d 0 := by
      simp only [hd, zero_add, ← two_mul, per, neg_sub]
    have : (0 : ℝ) ∈ uIcc (d 0) (d π) := by
      rw [e1, mem_uIcc]
      rcases le_total (d 0) 0 with k | k
      · exact Or.inl ⟨k, by linarith⟩
      · exact Or.inr ⟨by linarith, k⟩
    exact intermediate_value_uIcc dc.continuousOn this
  have : q θ = q (θ + π) := by rw [← back, ← back, sub_eq_zero.1 hθ]
  have e2 : exp (((θ + π : ℝ) : ℂ) * I) = -exp (θ * I) := by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  simp only [hq, e2, mul_neg, add_right_inj] at this
  have z : ((r / 2 : ℝ) : ℂ) * exp (θ * I) = 0 := by linear_combination this / 2
  exact mul_ne_zero (by exact_mod_cast (by linarith : r / 2 ≠ 0)) (exp_ne_zero _) z

/-! ## The sphere -/

theorem chart_dil_pt (a : ℝ) (z : ℂ) : dilation a (pt z) = pt ((a : ℂ) * z) := rfl

theorem dil_dil (a b : ℝ) (p : Sph) : dilation a (dilation b p) = dilation (a * b) p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt ((a : ℂ) * ((b : ℂ) * z)) = pt (((a * b : ℝ) : ℂ) * z)
    push_cast
    rw [mul_assoc]

theorem chart_dil_injective {a : ℝ} (ha : a ≠ 0) : Function.Injective (dilation a) := fun p p' e => by
  have one : ∀ q : Sph, dilation 1 q = q := fun q => by
    induction q using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show pt (((1 : ℝ) : ℂ) * z) = pt z
      rw [ofReal_one, one_mul]
  have := congrArg (dilation a⁻¹) e
  rwa [dil_dil, dil_dil, inv_mul_cancel₀ ha, one, one] at this

theorem of_dil_half {a : ℝ} (ha : 0 ≤ a) {p : Sph} (h : dilation a p ∈ half) : p ∈ half := by
  induction p using OnePoint.rec with
  | infty => exact h
  | coe z =>
    have h' : 0 < ((a : ℂ) * z).im := N6_6.mem_of_pt_mem_half h
    rw [im_ofReal_mul] at h'
    exact N6_6.pt_mem_half (show 0 < z.im from pos_of_mul_pos_right h' ha)

theorem dil_half {a : ℝ} (ha : 0 < a) {p : Sph} (h : p ∈ half) : dilation a p ∈ half := by
  obtain ⟨z, hz, rfl⟩ := h
  refine N6_6.pt_mem_half (show 0 < ((a : ℂ) * z).im from ?_)
  rw [im_ofReal_mul]
  exact mul_pos ha hz

/-- The turn of an end, as a Möbius map. -/
theorem mob_turn (e : End) : Mob e.turn := by
  unfold End.turn
  split_ifs
  · exact ⟨continuous_id, Function.bijective_id, bijOn_id _, fun z _ => differentiableAt_id⟩
  · exact mob_exchange

theorem turn_turn (e : End) (p : Sph) : e.turn (e.turn p) = p := by
  unfold End.turn
  split_ifs
  · rfl
  · exact N3_2.exchange_exchange p

/-- The boundary of the half plane. -/
theorem bdry_cases {p : Sph} (h : p ∈ closure half) (hp : p ∉ half) : p = pole ∨ ∃ x : ℝ, p = pt x := by
  induction p using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe z =>
    have : z ∈ closure H := by
      rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
      exact h
    have le : 0 ≤ z.im := by
      have e : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOf_lt_im 0
      rwa [e] at this
    have ge : z.im ≤ 0 := not_lt.1 fun k => hp (N6_6.pt_mem_half k)
    exact Or.inr ⟨z.re, congrArg pt (Complex.ext rfl (by simp [le_antisymm ge le]))⟩

theorem exchange_real {x : ℝ} (hx : x ≠ 0) : exchange (pt x) = pt ((-x⁻¹ : ℝ) : ℂ) := by
  rw [N17_2Raw.exchange_pt (by exact_mod_cast hx)]
  congr 1
  push_cast
  ring

/-- A Möbius map of the half plane takes `0` and `∞` to two given boundary points, and a real point to a third. -/
theorem three_points {a b c : Sph} (ha : a = pole ∨ ∃ x : ℝ, a = pt x) (hb : b = pole ∨ ∃ x : ℝ, b = pt x)
    (hc : c = pole ∨ ∃ x : ℝ, c = pt x) (ab : a ≠ b) (cb : c ≠ b) :
    ∃ M : SphereMap, Mob M ∧ M (pt 0) = a ∧ M pole = b ∧ ∃ r : ℝ, M (pt r) = c := by
  rcases hb with rfl | ⟨xb, rfl⟩
  · obtain ⟨xa, rfl⟩ := ha.resolve_left ab
    obtain ⟨xc, rfl⟩ := hc.resolve_left cb
    refine ⟨translate xa, mob_translate xa, ?_, rfl, xc - xa, ?_⟩
    · rw [translate_pt, zero_add]
    · rw [translate_pt]; congr 1; push_cast; ring
  · have ex0 : exchange (pt 0) = pole := N17_2Ends.exchange_pt_zero
    have exi : exchange pole = pt 0 := by
      rw [← ex0, N3_2.exchange_exchange]
    obtain ⟨d, hd⟩ : ∃ d : ℝ, translate xb (exchange (pt d)) = a := by
      rcases ha with rfl | ⟨xa, rfl⟩
      · exact ⟨0, by rw [ofReal_zero, ex0]; rfl⟩
      · have ne : xb - xa ≠ 0 := sub_ne_zero.2 fun k => ab (by rw [k])
        refine ⟨(xb - xa)⁻¹, ?_⟩
        rw [exchange_real (inv_ne_zero ne), inv_inv, translate_pt]
        congr 1; push_cast; ring
    have M : Mob (translate xb ∘ exchange ∘ translate d) := (mob_translate xb).comp (mob_exchange.comp (mob_translate d))
    refine ⟨_, M, ?_, ?_, ?_⟩
    · show translate xb (exchange (translate d (pt 0))) = a
      rw [translate_pt, zero_add, hd]
    · show translate xb (exchange (translate d pole)) = pt xb
      rw [translate_pole, exi, translate_pt, zero_add]
    · rcases hc with rfl | ⟨xc, rfl⟩
      · refine ⟨-d, ?_⟩
        show translate xb (exchange (translate d (pt ((-d : ℝ) : ℂ)))) = pole
        rw [translate_pt]
        have : ((-d : ℝ) : ℂ) + (d : ℂ) = 0 := by push_cast; ring
        rw [this, ex0, translate_pole]
      · have ne : xb - xc ≠ 0 := sub_ne_zero.2 fun k => cb (by rw [k])
        refine ⟨(xb - xc)⁻¹ - d, ?_⟩
        show translate xb (exchange (translate d (pt (((xb - xc)⁻¹ - d : ℝ) : ℂ)))) = pt xc
        rw [translate_pt]
        have : (((xb - xc)⁻¹ - d : ℝ) : ℂ) + (d : ℂ) = (((xb - xc)⁻¹ : ℝ) : ℂ) := by push_cast; ring
        rw [this, exchange_real (inv_ne_zero ne), inv_inv, translate_pt]
        congr 1; push_cast; ring

/-! ## The chart -/

theorem chartStep : ChartStep := by
  intro J₀ J₁ r₀ r₁ ρ0 N₀ B₀ phys W S x₀ st _ _ _ z R room good fit _
  have hB : (J₀.box .redraw).F.box.valid := (box_valid st.ends.ok₀ st.allows₀).1
  have h₀ : FlankBoxes J₀ .redraw := flankBoxes st.ends.ok₀ .redraw
  have h₁ : FlankBoxes J₁ .redraw := flankBoxes st.ends.ok₁ .redraw
  set B := (J₀.box .redraw).F.box with hBdef
  set l0 : ℝ := Real.exp (J₀.e.sign * (z.1.1 + (J₀.box .redraw).off)) with hl0
  set l1 : ℝ := Real.exp (midS J₁ .redraw z) with hl1
  set l : ℝ := Real.exp (midT J₀ J₁ .redraw z) with hl
  have l00 : 0 < l0 := Real.exp_pos _
  have l10 : 0 < l1 := Real.exp_pos _
  have l0' : 0 < l := Real.exp_pos _
  have ll : l = l1 * l0 := by
    rw [hl, hl1, hl0, midT, Real.exp_add, mul_comm]
  have split : ∀ p : Sph, dilation l p = dilation l1 (dilation l0 p) := fun p => by rw [dil_dil, ll]
  have unsplit : ∀ (p : Sph) (t : Side), dilation l p ∈ seenFlank J₀ J₁ x₀ z t →
      dilation l0 p ∈ flankSet J₀ J₁ .redraw x₀ z t := by
    rintro p t ⟨q, hq, e⟩
    rw [split] at e
    rwa [chart_dil_injective l10.ne' e] at hq
  set K0 : Set Sph := halfᶜ ∪ ⋃ t, seenFlank J₀ J₁ x₀ z t with hK0
  set b0 : ℂ := midBasePoint J₁ .redraw with hb0
  -- the two heights and the three pieces
  set h0 : ℝ := vHeight B R.finish with hh0
  set h1 : ℝ := vHeight B z.2.2.start with hh1
  have across := room.across
  have joinR : R.finish ∈ B.v := fit.joinR
  have joinx : z.2.2.start ∈ B.v := fit.joinx
  have boxHalf : B.area ⊆ half := hB.2.2
  have vmem : ∀ s, vPoint B h0 h1 s ∈ B.area := fun s => mem_image_of_mem _ (vPoint_mem_frame _ _ _)
  have xarea : ∀ s ∈ unitInterval, z.2.2.run s ∈ B.area := fun s hs => by
    obtain ⟨y, ⟨⟨hy, -⟩, -⟩, e⟩ := across.2.2.2.1 ⟨s, hs, rfl⟩
    exact e ▸ mem_image_of_mem _ hy
  have Rhalf : ∀ s ∈ unitInterval, R.run s ∉ half → s = 0 := fun s hs k => by
    have : R.run s = R.run 0 := good.bdry ⟨⟨s, hs, rfl⟩, k⟩
    exact good.simple hs ⟨le_rfl, zero_le_one⟩ this
  have o0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have o1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  -- the start
  have startH : R.run 0 ∉ half := good.first
  have startNeg : R.run 0 ∈ J₀.e.turn '' (realPt '' Iio 0) := good.side ⟨⟨0, o0, rfl⟩, startH⟩
  obtain ⟨c0, c00, hc0⟩ : ∃ c : ℝ, c ≠ 0 ∧ R.run 0 = pt c ∧ True := by
    obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := startNeg
    have x0 : x ≠ 0 := (show x < 0 from hx).ne
    rw [← e]
    unfold End.turn
    split_ifs
    · exact ⟨x, x0, rfl, trivial⟩
    · exact ⟨-x⁻¹, neg_ne_zero.2 (inv_ne_zero x0), exchange_real x0, trivial⟩
  have Rfin : ∀ s ∈ unitInterval, R.run s ≠ pole := fun s hs k => by
    by_cases q : R.run s ∈ half
    · exact half_ne_pole q k
    · rw [Rhalf s hs q, hc0.1] at k
      exact OnePoint.coe_ne_infty _ k
  set ρ : ℝ → ℂ := fun s => (l : ℂ) * value (R.run s) with hρ
  set σ : ℝ → ℂ := fun s => (l : ℂ) * value (vPoint B h0 h1 s) with hσ
  set χ : ℝ → ℂ := fun s => (l : ℂ) * value (z.2.2.run s) with hχ
  have ptρ : ∀ s ∈ unitInterval, pt (ρ s) = dilation l (R.run s) := fun s hs => by
    conv_rhs => rw [← N4_5.pt_value' (Rfin s hs)]
    rfl
  have ptσ : ∀ s, pt (σ s) = dilation l (vPoint B h0 h1 s) := fun s => by
    conv_rhs => rw [← pt_value_half (boxHalf (vmem s))]
    rfl
  have ptχ : ∀ s ∈ unitInterval, pt (χ s) = dilation l (z.2.2.run s) := fun s hs => by
    conv_rhs => rw [← pt_value_half (boxHalf (xarea s hs))]
    rfl
  have valc : ∀ {f : ℝ → Sph} {s : Set ℝ}, ContinuousOn f s → (∀ t ∈ s, f t ≠ pole) →
      ContinuousOn (fun t => (l : ℂ) * value (f t)) s := by
    intro f s hf hne
    refine continuousOn_const.mul ?_
    rw [OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff]
    exact hf.congr fun t ht => N4_5.pt_value' (hne t ht)
  have ρc : ContinuousOn ρ (Icc 0 1) := valc (N1_2.continuousOn_run R) Rfin
  have σc : ContinuousOn σ (Icc 0 1) := by
    refine valc ?_ fun s _ => half_ne_pole (boxHalf (vmem s))
    exact ((continuous_vPoint hB).comp (by fun_prop : Continuous fun u : ℝ => ((h0, h1), u))).continuousOn
  have χc : ContinuousOn χ (Icc 0 1) :=
    valc (N1_2.continuousOn_run z.2.2) fun s hs => half_ne_pole (boxHalf (xarea s hs))
  have lne : (l : ℂ) ≠ 0 := by exact_mod_cast l0'.ne'
  have valinj : ∀ p p' : Sph, p ≠ pole → p' ≠ pole → (l : ℂ) * value p = (l : ℂ) * value p' → p = p' := by
    intro p p' hp hp' e
    rw [← N4_5.pt_value' hp, ← N4_5.pt_value' hp', mul_left_cancel₀ lne e]
  have ρi : InjOn ρ (Icc 0 1) := fun s hs t ht e =>
    good.simple hs ht (valinj _ _ (Rfin s hs) (Rfin t ht) e)
  have χi : InjOn χ (Icc 0 1) := fun s hs t ht e =>
    across.1 hs ht (valinj _ _ (half_ne_pole (boxHalf (xarea s hs))) (half_ne_pole (boxHalf (xarea t ht))) e)
  have imh : ∀ w : ℂ, pt w ∈ half → 0 < w.im := fun w hw => N6_6.mem_of_pt_mem_half hw
  have σim : ∀ s, 0 < (σ s).im := fun s => imh _ (by rw [ptσ]; exact dil_half l0' (boxHalf (vmem s)))
  have χim : ∀ s ∈ unitInterval, 0 < (χ s).im := fun s hs =>
    imh _ (by rw [ptχ s hs]; exact dil_half l0' (boxHalf (xarea s hs)))
  have ρim : ∀ s ∈ unitInterval, s ≠ 0 → 0 < (ρ s).im := fun s hs s0 =>
    imh _ (by rw [ptρ s hs]; exact dil_half l0' (not_not.1 fun k => s0 (Rhalf s hs k)))
  have ρ0e : ρ 0 = (l : ℂ) * c0 := by
    simp only [hρ, hc0.1]
    rfl
  have ρimz : (ρ 0).im = 0 := by rw [ρ0e, im_ofReal_mul, ofReal_im, mul_zero]
  have ρim' : ∀ s ∈ unitInterval, 0 ≤ (ρ s).im := fun s hs => by
    by_cases s0 : s = 0
    · rw [s0, ρimz]
    · exact (ρim s hs s0).le
  -- what was there before
  set F : Set ℂ := pt ⁻¹' K0 with hF
  have hK0c : IsClosed K0 := by
    have : Finite Side :=
      Finite.of_surjective (fun b : Bool => if b then Side.left else Side.right) fun s => by
        cases s
        exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
    refine IsClosed.union ?_ (isClosed_iUnion_of_finite fun t => ?_)
    · exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ N1_1.isOpen_H).isClosed_compl
    · exact ((hangs_flankSet h₀ h₁ fit t).dilate l10).compact.isClosed
  have Fc : IsClosed F := hK0c.preimage OnePoint.continuous_coe
  have low : ∀ w : ℂ, w.im ≤ 0 → w ∈ F := fun w hw =>
    Or.inl fun k => absurd (imh w k) (not_lt.2 hw)
  have bare_eq : bare J₀ J₁ x₀ z = connectedComponentIn K0ᶜ (pt b0) := rfl
  have b0K : pt b0 ∈ K0ᶜ := by
    obtain ⟨p, -, hp⟩ := room.meetsBox
    exact connectedComponentIn_nonempty_iff.1 ⟨p, hp⟩
  have b0F : b0 ∉ F := b0K
  have vF : ∀ p ∈ B.area, dilation l p ∉ K0 := by
    rintro p hp (k | k)
    · exact k (dil_half l0' (boxHalf hp))
    · obtain ⟨t, ht⟩ := mem_iUnion.1 k
      exact disjoint_left.1 (room.boxOff t) ht (mem_image_of_mem _ hp)
  -- where `R` meets what was there before
  have key : ∀ s ∈ unitInterval, ρ s ∈ F → s = 0 ∨
      dilation l0 (R.run s) ∈ closings J₀ J₁ .redraw x₀ z ∩ half := by
    intro s hs k
    by_cases s0 : s = 0
    · exact Or.inl s0
    refine Or.inr ?_
    have Rs : R.run s ∈ half := not_not.1 fun q => s0 (Rhalf s hs q)
    have k' : dilation l (R.run s) ∈ K0 := by rw [← ptρ s hs]; exact k
    rcases k' with k' | k'
    · exact absurd (dil_half l0' Rs) k'
    obtain ⟨t, ht⟩ := mem_iUnion.1 k'
    have hf := unsplit _ t ht
    have H0 : dilation l0 (R.run s) ∈ half := dil_half l00 Rs
    have inc : dilation l0 (R.run s) ∈ compl J₀ .redraw R z := mem_image_of_mem _ (Or.inl ⟨s, hs, rfl⟩)
    refine ⟨?_, H0⟩
    rcases hf with (hf | hf) | hf
    · exact absurd (mem_iUnion.2 ⟨t, hf⟩) (disjoint_left.1 good.offFlanks ⟨inc, H0⟩)
    · exact mem_iUnion.2 ⟨t, Or.inl hf⟩
    · exact mem_iUnion.2 ⟨t, Or.inr hf⟩
  -- the part of `R` which is kept
  obtain ⟨t0, t00, t01, meet1, lost⟩ : ∃ t0 : ℝ, 0 ≤ t0 ∧ t0 < 1 ∧ (ρ '' Icc t0 1 ∩ F).Subsingleton ∧
      ∀ s ∈ Ico 0 t0, ρ s ∉ connectedComponentIn Fᶜ b0 := by
    by_cases hit : ∃ s ∈ unitInterval, dilation l0 (R.run s) ∈ closings J₀ J₁ .redraw x₀ z ∩ half
    swap
    · refine ⟨0, le_rfl, zero_lt_one, ?_, fun s hs => absurd hs.2 (not_lt.2 hs.1)⟩
      have : ρ '' Icc 0 1 ∩ F ⊆ {ρ 0} := by
        rintro w ⟨⟨s, hs, rfl⟩, k⟩
        rcases key s hs k with s0 | h
        · rw [s0]; rfl
        · exact absurd ⟨s, hs, h⟩ hit
      exact subsingleton_singleton.anti this
    obtain ⟨t0, ht0, hq⟩ := hit
    have inc : ∀ s ∈ unitInterval, dilation l0 (R.run s) ∈ closings J₀ J₁ .redraw x₀ z ∩ half →
        dilation l0 (R.run s) ∈ compl J₀ .redraw R z ∩ closings J₀ J₁ .redraw x₀ z ∩ half := fun s hs h =>
      ⟨⟨mem_image_of_mem _ (Or.inl ⟨s, hs, rfl⟩), h.1⟩, h.2⟩
    have uniq : ∀ s ∈ unitInterval, dilation l0 (R.run s) ∈ closings J₀ J₁ .redraw x₀ z ∩ half → s = t0 :=
      fun s hs h => good.simple hs ht0 (chart_dil_injective l00.ne' (good.once (inc s hs h) (inc t0 ht0 hq)))
    have tne : t0 ≠ 0 := fun k => startH (of_dil_half l00.le (k ▸ hq.2))
    have tpos : 0 < t0 := lt_of_le_of_ne ht0.1 tne.symm
    have t1 : t0 < 1 := by
      refine lt_of_le_of_ne ht0.2 fun k => ?_
      -- the finish of `R` is in the box, off the closings
      have fin : R.run 1 ∈ B.area := by
        obtain ⟨y, ⟨hy, -⟩, e⟩ := joinR
        exact ⟨y, hy, e⟩
      have : dilation l (R.run 1) ∈ K0 := by
        refine Or.inr (mem_iUnion.2 ?_)
        have := hq.1
        rw [k] at this
        obtain ⟨t, ht⟩ := mem_iUnion.1 this
        refine ⟨t, dilation l0 (R.run 1), ?_, (split _).symm⟩
        rcases ht with ht | ht
        exacts [Or.inl (Or.inr ht), Or.inr ht]
      exact vF _ fin this
    refine ⟨t0, ht0.1, t1, ?_, fun s hs => ?_⟩
    · have : ρ '' Icc t0 1 ∩ F ⊆ {ρ t0} := by
        rintro w ⟨⟨s, hs, rfl⟩, k⟩
        have sI : s ∈ unitInterval := ⟨ht0.1.trans hs.1, hs.2⟩
        rcases key s sI k with s0 | h
        · exact absurd (hs.1.trans_eq s0) (not_le.2 tpos)
        · rw [uniq s sI h]; rfl
      exact subsingleton_singleton.anti this
    intro lies
    have sI : s ∈ unitInterval := ⟨hs.1, hs.2.le.trans ht0.2⟩
    have s0 : s ≠ 0 := fun k => by
      have : ρ s ∈ F := low _ (by rw [k, ρimz])
      exact connectedComponentIn_subset _ _ lies this
    have spos : 0 < s := lt_of_le_of_ne hs.1 s0.symm
    have sub : ρ '' Ioo 0 t0 ⊆ Fᶜ := by
      rintro w ⟨s', hs', rfl⟩ k
      have sI' : s' ∈ unitInterval := ⟨hs'.1.le, hs'.2.le.trans ht0.2⟩
      rcases key s' sI' k with q | h
      · exact hs'.1.ne' q
      · exact hs'.2.ne (uniq s' sI' h)
    have pc : IsPreconnected (ρ '' Ioo 0 t0) := isPreconnected_Ioo.image _
      (ρc.mono fun u hu => ⟨hu.1.le, hu.2.le.trans ht0.2⟩)
    have inside : ρ '' Ioo 0 t0 ⊆ connectedComponentIn Fᶜ b0 := by
      rw [connectedComponentIn_eq lies]
      exact pc.subset_connectedComponentIn (mem_image_of_mem ρ ⟨spos, hs.2⟩) sub
    have cl : ρ 0 ∈ closure (connectedComponentIn Fᶜ b0) := by
      refine closure_mono inside ?_
      have : ContinuousWithinAt ρ (Ioo 0 t0) 0 := (ρc 0 o0).mono fun u hu => ⟨hu.1.le, hu.2.le.trans ht0.2⟩
      refine this.mem_closure_image ?_
      rw [closure_Ioo tpos.ne]
      exact left_mem_Icc.2 tpos.le
    have inbare : dilation l (R.run 0) ∈ closure (bare J₀ J₁ x₀ z) := by
      rw [← ptρ 0 o0, bare_eq]
      have : pt '' connectedComponentIn Fᶜ b0 ⊆ connectedComponentIn K0ᶜ (pt b0) := by
        refine (isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
          (mem_image_of_mem pt (mem_connectedComponentIn b0F)) ?_
        rintro _ ⟨w, hw, rfl⟩
        have : w ∈ Fᶜ := connectedComponentIn_subset _ _ hw
        exact this
      exact closure_mono this (map_mem_closure OnePoint.continuous_coe cl (mapsTo_image _ _))
    have q1 := inc t0 ht0 hq
    have q2 := good.negRay q1
    obtain ⟨t, tneg, q3⟩ := mem_iUnion₂.1 q2
    obtain ⟨P, hP, q4⟩ := mem_iUnion₂.1 q3
    have finish : (farTail J₀ .redraw (x₀.c t) x₀.D₀ t P).finish ∈ half := by
      obtain ⟨p, ⟨u, hu⟩, e⟩ := q4
      have m1 : p ∈ half := of_dil_half (Real.exp_pos _).le (e ▸ hq.2)
      rw [← hu] at m1
      have m2 := (mob_turn J₀.e).half.mapsTo m1
      rw [turn_turn] at m2
      have m3 := of_dil_half u.2.1 m2
      have m4 := (mob_turn J₀.e).half.mapsTo m3
      rwa [turn_turn] at m4
    have mem : dilation l (R.run 0) ∈ ⋃ t', seenFlank J₀ J₁ x₀ z t' :=
      room.flankOffRay t tneg P hP finish
        ⟨inbare, mem_image_of_mem _ ⟨good.near ⟨0, o0, rfl⟩, startNeg⟩⟩
    obtain ⟨t', ht'⟩ := mem_iUnion.1 mem
    exact good.start ⟨_, ⟨mem_image_of_mem _ ⟨t0, ht0, rfl⟩, hq.1⟩, hq.2⟩ t' (unsplit _ t' ht')
  -- the three cuts
  set Ac : Set ℂ := ρ '' Icc 0 1 ∪ σ '' Icc 0 1 ∪ χ '' Icc 0 1 with hAc
  set γ1 : ℝ → ℂ := fun s => ρ (t0 + s * (1 - t0)) with hγ1
  have par : MapsTo (fun s : ℝ => t0 + s * (1 - t0)) (Icc 0 1) (Icc t0 1) := fun s hs =>
    ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
  have parI : Icc t0 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left t00
  have γ1c : ContinuousOn γ1 (Icc 0 1) := ρc.comp (by fun_prop) (par.mono_right parI)
  have γ1i : InjOn γ1 (Icc 0 1) := fun s hs t ht e => by
    have := ρi (parI (par hs)) (parI (par ht)) e
    have h' : (s - t) * (1 - t0) = 0 := by linear_combination this
    exact sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_right (sub_pos.2 t01).ne')
  have γ1s : γ1 '' Icc 0 1 ⊆ ρ '' Icc t0 1 := by
    rintro w ⟨s, hs, rfl⟩
    exact mem_image_of_mem ρ (par hs)
  have vp0 : vPoint B h0 h1 0 = R.run 1 := (vPoint_vHeight hB joinR).1 h1
  have vp1 : vPoint B h0 h1 1 = z.2.2.run 0 := (vPoint_vHeight hB joinx).2 h0
  have σ0 : σ 0 = ρ 1 := by simp only [hσ, hρ, vp0]
  have σ1 : σ 1 = χ 0 := by simp only [hσ, hχ, vp1]
  have end1 : ρ 1 ∈ γ1 '' Icc 0 1 := ⟨1, o1, by
    show ρ (t0 + 1 * (1 - t0)) = ρ 1
    congr 1; ring⟩
  -- the piece of the gate side
  have vcase : h0 = h1 ∧ σ '' Icc 0 1 = {ρ 1} ∨ InjOn σ (Icc 0 1) := by
    by_cases e : h0 = h1
    · refine Or.inl ⟨e, ?_⟩
      have c : ∀ s, σ s = σ 0 := fun s => by
        have : ∀ u : ℝ, (1 - u) * h0 + u * h1 = h0 := fun u => by rw [← e]; ring
        simp only [hσ, vPoint, this]
      refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨0, o0, σ0⟩)
      rintro _ ⟨s, -, rfl⟩
      rw [c, σ0]; rfl
    · refine Or.inr fun s hs t ht k => ?_
      have hm : ∀ p ∈ B.v, vHeight B p ∈ Icc (-4 : ℝ) 4 := by
        rintro p ⟨y, ⟨hy, -⟩, rfl⟩
        have : vHeight B (B.F y) = y.im := by
          have m : B.F y ∈ B.area := mem_image_of_mem _ hy
          rw [vHeight, if_pos m, hB.2.1.leftInvOn_invFunOn hy]
        rw [this]
        exact abs_le.1 hy.2
      have hm0 := hm _ joinR
      have hm1 := hm _ joinx
      have clamp : ∀ u ∈ Icc (0 : ℝ) 1, max (-4) (min 4 ((1 - u) * h0 + u * h1)) = (1 - u) * h0 + u * h1 := by
        intro u hu
        have a : -4 ≤ (1 - u) * h0 + u * h1 := by nlinarith [hu.1, hu.2, hm0.1, hm1.1]
        have b : (1 - u) * h0 + u * h1 ≤ 4 := by nlinarith [hu.1, hu.2, hm0.2, hm1.2]
        rw [min_eq_right b, max_eq_right a]
      have k' := valinj _ _ (half_ne_pole (boxHalf (vmem s))) (half_ne_pole (boxHalf (vmem t))) k
      have := congrArg Complex.im (hB.2.1 (vPoint_mem_frame h0 h1 s) (vPoint_mem_frame h0 h1 t) k')
      simp only at this
      rw [clamp s hs, clamp t ht] at this
      have h' : (s - t) * (h1 - h0) = 0 := by linear_combination this
      exact sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_right (sub_ne_zero.2 (Ne.symm e)))
  -- meeting the earlier pieces
  have xF : ∀ s ∈ unitInterval, χ s ∉ F := fun s hs k => vF _ (xarea s hs) (by rw [← ptχ s hs]; exact k)
  have σF : ∀ s, σ s ∉ F := fun s k => vF _ (vmem s) (by rw [← ptσ s]; exact k)
  have σρ : ∀ s ∈ unitInterval, ∀ u ∈ unitInterval, σ s = ρ u → ρ u = ρ 1 := fun s hs u hu e => by
    have e' := valinj _ _ (half_ne_pole (boxHalf (vmem s))) (Rfin u hu) e
    have : R.run u = R.run 1 := by
      refine good.joint ⟨⟨u, hu, rfl⟩, ?_⟩
      rw [← e']
      exact mem_image_of_mem _ hs
    simp only [hρ, this]
  have xx : ∀ s ∈ unitInterval, ∀ w : ℂ, χ s = w → (w ∈ ρ '' Icc 0 1 ∨ w ∈ σ '' Icc 0 1) → χ s = χ 0 := by
    intro s hs w e hw
    have m : z.2.2.run s ∈ R.trace ∪ vSeg B h0 h1 := by
      rcases hw with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · exact Or.inl ⟨u, hu, (valinj _ _ (half_ne_pole (boxHalf (xarea s hs))) (Rfin u hu) e).symm⟩
      · exact Or.inr ⟨u, hu, (valinj _ _ (half_ne_pole (boxHalf (xarea s hs))) (half_ne_pole (boxHalf (vmem u))) e).symm⟩
    have : z.2.2.run s = z.2.2.run 0 := good.cross ⟨m, ⟨s, hs, rfl⟩⟩
    simp only [hχ, this]
  have cuts : ∀ w ∈ connectedComponentIn Fᶜ b0, w ∉ Ac → b0 ∉ Ac →
      w ∈ connectedComponentIn (F ∪ γ1 '' Icc 0 1 ∪ σ '' Icc 0 1 ∪ χ '' Icc 0 1)ᶜ b0 := by
    intro w hw wA bA
    have n1 : ∀ y, y ∉ Ac → y ∉ γ1 '' Icc 0 1 := fun y hy k => by
      obtain ⟨u, hu, e⟩ := γ1s k
      exact hy (Or.inl (Or.inl ⟨u, parI hu, e⟩))
    have nσ : ∀ y, y ∉ Ac → y ∉ σ '' Icc 0 1 := fun y hy k => hy (Or.inl (Or.inr k))
    have nχ : ∀ y, y ∉ Ac → y ∉ χ '' Icc 0 1 := fun y hy k => hy (Or.inr k)
    have c1 : w ∈ connectedComponentIn (F ∪ γ1 '' Icc 0 1)ᶜ b0 :=
      cut_joined Fc low γ1c γ1i (fun s hs => ρim' _ (parI (par hs)))
        (meet1.anti (inter_subset_inter_left _ γ1s)) b0F hw (n1 _ bA) (n1 _ wA)
    have F1c : IsClosed (F ∪ γ1 '' Icc 0 1) := Fc.union (isCompact_Icc.image_of_continuousOn γ1c).isClosed
    have c2 : w ∈ connectedComponentIn (F ∪ γ1 '' Icc 0 1 ∪ σ '' Icc 0 1)ᶜ b0 := by
      rcases vcase with ⟨-, e⟩ | σi
      · rw [e, union_eq_self_of_subset_right (s := F ∪ γ1 '' Icc 0 1) (singleton_subset_iff.2 (Or.inr end1))]
        exact c1
      · have m2 : (σ '' Icc 0 1 ∩ (F ∪ γ1 '' Icc 0 1)).Subsingleton := by
          have : σ '' Icc 0 1 ∩ (F ∪ γ1 '' Icc 0 1) ⊆ {ρ 1} := by
            rintro _ ⟨⟨s, hs, rfl⟩, k | k⟩
            · exact absurd k (σF s)
            · obtain ⟨u, hu, e⟩ := γ1s k
              show σ s = ρ 1
              rw [← e]
              exact σρ s hs u (parI hu) e.symm
          exact subsingleton_singleton.anti this
        exact cut_joined F1c (fun y hy => Or.inl (low y hy)) σc σi (fun s _ => (σim s).le) m2
          (fun k => k.elim b0F (n1 _ bA)) c1 (nσ _ bA) (nσ _ wA)
    have F2c : IsClosed (F ∪ γ1 '' Icc 0 1 ∪ σ '' Icc 0 1) :=
      F1c.union (isCompact_Icc.image_of_continuousOn σc).isClosed
    have m3 : (χ '' Icc 0 1 ∩ (F ∪ γ1 '' Icc 0 1 ∪ σ '' Icc 0 1)).Subsingleton := by
      have : χ '' Icc 0 1 ∩ (F ∪ γ1 '' Icc 0 1 ∪ σ '' Icc 0 1) ⊆ {χ 0} := by
        rintro _ ⟨⟨s, hs, rfl⟩, (k | k) | k⟩
        · exact absurd k (xF s hs)
        · obtain ⟨u, hu, e⟩ := γ1s k
          exact xx s hs _ rfl (Or.inl ⟨u, parI hu, e⟩)
        · exact xx s hs _ rfl (Or.inr k)
      exact subsingleton_singleton.anti this
    exact cut_joined F2c (fun y hy => Or.inl (Or.inl (low y hy))) χc χi (fun s hs => (χim s hs).le) m3
      (fun k => k.elim (fun k => k.elim b0F (n1 _ bA)) (nσ _ bA)) c2 (nχ _ bA) (nχ _ wA)
  -- the region
  have ptA : ∀ w ∈ Ac, pt w ∈ dilation l '' midBase B R z.2.2 := by
    rintro w ((⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩)
    · rw [ptρ s hs]; exact mem_image_of_mem _ (Or.inl (Or.inl ⟨s, hs, rfl⟩))
    · rw [ptσ]; exact mem_image_of_mem _ (Or.inl (Or.inr (mem_image_of_mem _ hs)))
    · rw [ptχ s hs]; exact mem_image_of_mem _ (Or.inr ⟨s, hs, rfl⟩)
  have Apt : ∀ p ∈ dilation l '' midBase B R z.2.2, ∃ w ∈ Ac, p = pt w := by
    rintro _ ⟨y, (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩, rfl⟩
    · exact ⟨ρ s, Or.inl (Or.inl ⟨s, hs, rfl⟩), (ptρ s hs).symm⟩
    · exact ⟨σ s, Or.inl (Or.inr ⟨s, hs, rfl⟩), (ptσ s).symm⟩
    · exact ⟨χ s, Or.inr ⟨s, hs, rfl⟩, (ptχ s hs).symm⟩
  have trimKe : trimK J₀ J₁ .redraw x₀ R z = K0 ∪ dilation l '' midBase B R z.2.2 := by
    have e1 : closings J₀ J₁ .redraw x₀ z = ⋃ t, (closing J₀ .redraw (x₀.c t) x₀.D₀ z.1.1 t (z.2.1 t) ∪
        closing J₁ .redraw (x₀.c t) x₀.D₁ z.1.2 t (z.2.1 t)) := rfl
    have e2 : (⋃ t, seenFlank J₀ J₁ x₀ z t) =
        (⋃ t, dilation l1 '' (z.2.1 t).trace) ∪ dilation l1 '' closings J₀ J₁ .redraw x₀ z := by
      rw [e1, image_iUnion, ← iUnion_union_distrib]
      refine iUnion_congr fun t => ?_
      simp only [seenFlank, flankSet, ← hl1, image_union, union_assoc]
    show midCut B R (midS J₁ .redraw z) (midT J₀ J₁ .redraw z) z.2 ∪ dilation l1 '' closings J₀ J₁ .redraw x₀ z = _
    rw [hK0, e2]
    simp only [midCut, ← hl1, ← hl]
    ac_rfl
  have base_off : b0 ∉ Ac := fun k => by
    obtain ⟨y, hy, e⟩ := ptA _ k
    rcases hy with (hy | hy) | hy
    · exact room.baseNear (e ▸ mem_image_of_mem _ (good.near hy))
    · obtain ⟨s, -, rfl⟩ := hy
      exact room.baseBox (e ▸ mem_image_of_mem _ (vmem s))
    · obtain ⟨s, hs, rfl⟩ := hy
      exact room.baseBox (e ▸ mem_image_of_mem _ (xarea s hs))
  set U := trimU J₀ J₁ .redraw x₀ R z with hU
  have Ue : U = connectedComponentIn (trimK J₀ J₁ .redraw x₀ R z)ᶜ (pt b0) := rfl
  have b0W : b0 ∈ (F ∪ Ac)ᶜ := fun k => k.elim b0F base_off
  set Uc := connectedComponentIn (F ∪ Ac)ᶜ b0 with hUc
  have UcU : pt '' Uc ⊆ U := by
    rw [Ue]
    refine (isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem pt (mem_connectedComponentIn b0W)) ?_
    rintro _ ⟨w, hw, rfl⟩ k
    rw [trimKe] at k
    have w' := connectedComponentIn_subset _ _ hw
    rcases k with k | k
    · exact w' (Or.inl k)
    · obtain ⟨y, hy, e⟩ := Apt _ k
      exact w' (Or.inr (OnePoint.coe_injective e ▸ hy))
  have most : connectedComponentIn Fᶜ b0 \ Ac ⊆ Uc := by
    rintro w ⟨hw, wA⟩
    have c := cuts w hw wA base_off
    set V := connectedComponentIn (F ∪ γ1 '' Icc 0 1 ∪ σ '' Icc 0 1 ∪ χ '' Icc 0 1)ᶜ b0 with hV
    have Vs := connectedComponentIn_subset (F ∪ γ1 '' Icc 0 1 ∪ σ '' Icc 0 1 ∪ χ '' Icc 0 1)ᶜ b0
    have bV : b0 ∈ V := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨w, c⟩)
    have VB : V ⊆ connectedComponentIn Fᶜ b0 := isPreconnected_connectedComponentIn.subset_connectedComponentIn bV
      fun y hy k => Vs hy (Or.inl (Or.inl (Or.inl k)))
    have VA : V ⊆ (F ∪ Ac)ᶜ := by
      rintro y hy (k | (⟨s, hs, rfl⟩ | k) | k)
      · exact Vs hy (Or.inl (Or.inl (Or.inl k)))
      · rcases lt_or_ge s t0 with q | q
        · exact lost s ⟨hs.1, q⟩ (VB hy)
        · refine Vs hy (Or.inl (Or.inl (Or.inr ⟨(s - t0) / (1 - t0), ?_, ?_⟩)))
          · have d : 0 < 1 - t0 := sub_pos.2 t01
            exact ⟨div_nonneg (by linarith) d.le, (div_le_one d).2 (by linarith [hs.2])⟩
          · show ρ (t0 + (s - t0) / (1 - t0) * (1 - t0)) = ρ s
            rw [div_mul_cancel₀ _ (sub_pos.2 t01).ne', add_sub_cancel]
      · exact Vs hy (Or.inl (Or.inr k))
      · exact Vs hy (Or.inr k)
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn bV VA c
  have thin : Dense Acᶜ := by
    have d1 := arc_dense ρc ρi
    have d3 := arc_dense χc χi
    have c1 : IsOpen (ρ '' Icc 0 1)ᶜ := (isCompact_Icc.image_of_continuousOn ρc).isClosed.isOpen_compl
    have c2 : IsOpen (σ '' Icc 0 1)ᶜ := (isCompact_Icc.image_of_continuousOn σc).isClosed.isOpen_compl
    have c3 : IsOpen (χ '' Icc 0 1)ᶜ := (isCompact_Icc.image_of_continuousOn χc).isClosed.isOpen_compl
    have d2 : Dense (σ '' Icc 0 1)ᶜ := by
      rcases vcase with ⟨-, e⟩ | σi
      · rw [e]; exact dense_compl_singleton _
      · exact arc_dense σc σi
    rw [hAc, compl_union, compl_union]
    exact (d1.inter_of_isOpen_left d2 c1).inter_of_isOpen_left d3 (c1.inter c2)
  have Bcl : connectedComponentIn Fᶜ b0 ⊆ closure Uc :=
    (thin.open_subset_closure_inter Fc.isOpen_compl.connectedComponentIn).trans
      (closure_mono fun w hw => most ⟨hw.1, hw.2⟩)
  have bareU : closure (bare J₀ J₁ x₀ z) ⊆ closure U := by
    refine closure_minimal ?_ isClosed_closure
    intro p hp
    have sub : connectedComponentIn K0ᶜ (pt b0) ⊆ range (pt) := fun q hq => by
      have : q ∈ half := not_not.1 fun k => connectedComponentIn_subset _ _ hq (Or.inl k)
      obtain ⟨w, -, rfl⟩ := this
      exact ⟨w, rfl⟩
    have e : pt '' (pt ⁻¹' connectedComponentIn K0ᶜ (pt b0)) = connectedComponentIn K0ᶜ (pt b0) :=
      image_preimage_eq_of_subset sub
    have pc : IsPreconnected (pt ⁻¹' connectedComponentIn K0ᶜ (pt b0)) := by
      rw [← OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image]
      show IsPreconnected (pt '' (pt ⁻¹' connectedComponentIn K0ᶜ (pt b0)))
      rw [e]
      exact isPreconnected_connectedComponentIn
    have inF : pt ⁻¹' connectedComponentIn K0ᶜ (pt b0) ⊆ connectedComponentIn Fᶜ b0 :=
      pc.subset_connectedComponentIn (mem_connectedComponentIn b0K)
        fun w hw => connectedComponentIn_subset K0ᶜ (pt b0) hw
    rw [bare_eq, ← e] at hp
    obtain ⟨w, hw, rfl⟩ := hp
    exact closure_mono UcU (map_mem_closure OnePoint.continuous_coe (Bcl (inF hw)) (mapsTo_image _ _))
  have tipA : midTip J₀ J₁ .redraw z = pt (χ 1) := (ptχ 1 o1).symm
  have tipbare : midTip J₀ J₁ .redraw z ∈ bare J₀ J₁ x₀ z := by
    have pc : IsPreconnected (seenBox J₀ J₁ z) := by
      have cv : Convex ℝ EndBox.frame := by
        have e : EndBox.frame = Complex.reLm ⁻¹' Icc (-4) 5 ∩ Complex.imLm ⁻¹' Icc (-4) 4 := by
          ext y
          simp only [EndBox.frame, abs_le, mem_setOf_eq, mem_inter_iff, mem_preimage, reLm_coe, imLm_coe, mem_Icc]
        rw [e]
        exact ((convex_Icc _ _).linear_preimage _).inter ((convex_Icc _ _).linear_preimage _)
      exact (cv.isPreconnected.image _ hB.1).image _ (N17_2Rev.continuous_dilation l0').continuousOn
    obtain ⟨p, pS, pb⟩ := room.meetsBox
    have sub : seenBox J₀ J₁ z ⊆ connectedComponentIn K0ᶜ p := by
      refine pc.subset_connectedComponentIn pS ?_
      rintro _ ⟨y, hy, rfl⟩
      exact vF y hy
    rw [bare_eq] at pb ⊢
    rw [connectedComponentIn_eq pb]
    exact sub (mem_image_of_mem _ (xarea 1 o1))
  have tipU : midTip J₀ J₁ .redraw z ∈ closure U := bareU (subset_closure tipbare)
  have launchU : J₀.e.turn (pt 0) ∈ closure U := bareU room.atFirst
  have farU : J₁.e.turn (pt 0) ∈ closure U := bareU room.atOther
  -- the chart
  have bK : pt (midBasePoint J₁ .redraw) ∉ trimK J₀ J₁ .redraw x₀ R z := by
    rw [trimKe]
    rintro (k | k)
    · exact b0K k
    · obtain ⟨y, hy, e⟩ := Apt _ k
      exact base_off (by rw [show b0 = y from OnePoint.coe_injective e]; exact hy)
  obtain ⟨f0, hf0⟩ := exists_trimU_extended h₀ h₁ hB fit bK
  rw [← hU] at hf0
  have Uhalf : U ⊆ half := fun p hp => by
    rw [Ue] at hp
    refine not_not.1 fun k => connectedComponentIn_subset _ _ hp ?_
    rw [trimKe]
    exact Or.inl (Or.inl k)
  have img : closure U ⊆ f0 '' closure half := by
    have cpt : IsCompact (f0 '' closure half) := isClosed_closure.isCompact.image_of_continuousOn hf0.2
    refine closure_minimal ?_ cpt.isClosed
    rw [← hf0.1.2.2.1.image_eq]
    exact image_mono subset_closure
  have pre : ∀ p ∈ closure U, p ∉ U → ∃ u ∈ closure half, f0 u = p ∧ (u = pole ∨ ∃ x : ℝ, u = pt x) := by
    intro p hp pn
    obtain ⟨u, hu, e⟩ := img hp
    exact ⟨u, hu, e, bdry_cases hu fun k => pn (e ▸ hf0.1.2.2.1.mapsTo k)⟩
  have tipK : midTip J₀ J₁ .redraw z ∉ U := fun k => by
    rw [Ue] at k
    refine connectedComponentIn_subset _ _ k ?_
    rw [trimKe, tipA]
    exact Or.inr (ptA _ (Or.inr ⟨1, o1, rfl⟩))
  have tipH : midTip J₀ J₁ .redraw z ∈ half := by
    rw [tipA, ptχ 1 o1]; exact dil_half l0' (boxHalf (xarea 1 o1))
  have p0 : pt 0 ∉ half := fun k => lt_irrefl (0 : ℝ) (by simpa using imh 0 k)
  have endH : ∀ e : End, e.turn (pt 0) ∉ half := fun e k => by
    have := (mob_turn e).half.mapsTo k
    rw [turn_turn] at this
    exact p0 this
  have two : ∀ a b c : End, a ≠ c → b ≠ c → a = b := by
    intro a b c
    cases a <;> cases b <;> cases c <;> simp
  have S0 : J₀.e.turn (J₁.e.turn (pt 0)) = pole := by
    have ne := st.ends.other
    have ex0 : exchange (pt 0) = pole := N17_2Ends.exchange_pt_zero
    unfold End.turn
    split_ifs with a b b
    · exact absurd (a.trans b.symm) ne
    · exact ex0
    · show exchange (pt 0) = pole
      exact ex0
    · exact absurd (two _ _ _ a b) ne
  have launch_far : J₀.e.turn (pt 0) ≠ J₁.e.turn (pt 0) := fun k => by
    have := congrArg J₀.e.turn k
    rw [turn_turn, S0] at this
    exact OnePoint.coe_ne_infty _ this
  obtain ⟨ut, -, et, bt⟩ := pre _ tipU tipK
  obtain ⟨uf, -, ef, bf⟩ := pre _ farU fun k => endH _ (Uhalf k)
  obtain ⟨ul, -, el, bl⟩ := pre _ launchU fun k => endH _ (Uhalf k)
  obtain ⟨M, mM, M0, Mi, r, Mr⟩ := three_points bt bf bl
    (fun k => endH J₁.e (by rw [← ef, ← k, et]; exact tipH))
    (fun k => launch_far (by rw [← el, ← ef, k]))
  set f : SphereMap := f0 ∘ M with hf
  have fe : Extended f half U := mM.pre hf0
  have f0t : f (pt 0) = midTip J₀ J₁ .redraw z := by rw [hf, Function.comp_apply, M0, et]
  have fpole : f pole = J₁.e.turn (pt 0) := by rw [hf, Function.comp_apply, Mi, ef]
  have fr : f (pt r) = J₀.e.turn (pt 0) := by rw [hf, Function.comp_apply, Mr, el]
  -- the orientation
  set T : SphereMap := J₀.e.turn with hT
  have mT : Mob T := mob_turn _
  set G : SphereMap := T ∘ f with hG
  have Ge : Extended G half (T '' U) := mT.post Uhalf fe
  set g : ℂ → ℂ := localCoord G with hg
  have Gpt : ∀ w ∈ H, G (pt w) = pt (g w) ∧ g w ∈ H := fun w hw => by
    have m := Ge.1.2.2.1.mapsTo (N6_6.pt_mem_half hw)
    have m' : G (pt w) ∈ half := by
      obtain ⟨p, hp, e⟩ := m
      exact e ▸ mT.half.mapsTo (Uhalf hp)
    have e : G (pt w) = pt (g w) := (pt_value_half m').symm
    exact ⟨e, N6_6.mem_of_pt_mem_half (e ▸ m')⟩
  have gd : DifferentiableOn ℂ g H := fun w hw => by
    refine (Ge.1.2.2.2.2 w (N6_6.pt_mem_half hw) ?_).differentiableWithinAt
    rw [(Gpt w hw).1]
    exact OnePoint.coe_ne_infty _
  have gi : InjOn g H := fun w hw w' hw' e => by
    have : G (pt w) = G (pt w') := by rw [(Gpt w hw).1, (Gpt w' hw').1, e]
    exact OnePoint.coe_injective (Ge.1.2.2.1.injOn (N6_6.pt_mem_half hw) (N6_6.pt_mem_half hw') this)
  have gm : MapsTo g H H := fun w hw => (Gpt w hw).2
  have ptcl : ∀ x : ℝ, pt x ∈ closure half := fun x => by
    refine map_mem_closure OnePoint.continuous_coe (?_ : (x : ℂ) ∈ closure H) (mapsTo_image _ _)
    have e : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOf_lt_im 0
    rw [e]
    simp
  have lim : ∀ (x : ℝ) (q : ℂ), G (pt x) = pt q → Tendsto g (𝓝[H] (x : ℂ)) (𝓝 q) := by
    intro x q e
    rw [OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff]
    have a : Tendsto (fun w : ℂ => pt w) (𝓝[H] (x : ℂ)) (𝓝[closure half] (pt x)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩
      exact eventually_nhdsWithin_of_forall fun w hw => subset_closure (N6_6.pt_mem_half hw)
    have b := (Ge.2 _ (ptcl x)).tendsto.comp a
    rw [e] at b
    exact b.congr' (eventually_nhdsWithin_of_forall fun w hw => (Gpt w hw).1)
  have G_r : G (pt r) = pt 0 := by rw [hG, Function.comp_apply, fr, hT, turn_turn]
  have tipT : T (midTip J₀ J₁ .redraw z) ∈ half := mT.half.mapsTo tipH
  set w1 : ℂ := value (T (midTip J₀ J₁ .redraw z)) with hw1
  have ptw1 : pt w1 = T (midTip J₀ J₁ .redraw z) := pt_value_half tipT
  have G_0 : G (pt (0 : ℝ)) = pt w1 := by rw [ptw1, hG, Function.comp_apply, ofReal_zero, f0t]
  have h2 := lim r 0 G_r
  have h1' := lim 0 w1 G_0
  have hinf : Tendsto (fun t : ℝ => ‖g (r + t * I)‖) atTop atTop := by
    have up : ∀ t : ℝ, 0 < t → (r : ℂ) + t * I ∈ H := fun t ht => by
      show 0 < ((r : ℂ) + t * I).im
      simpa using ht
    have far : Tendsto (fun t : ℝ => (r : ℂ) + t * I) atTop (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_atTop_mono' atTop ?_ tendsto_id
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have := Complex.abs_im_le_norm ((r : ℂ) + t * I)
      simp [abs_of_nonneg ht] at this
      exact this
    have a : Tendsto (fun t : ℝ => pt ((r : ℂ) + t * I)) atTop (𝓝[closure half] pole) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have c : Tendsto (fun w : ℂ => (w : OnePoint ℂ)) (cocompact ℂ) (𝓝 OnePoint.infty) := by
          rw [← coclosedCompact_eq_cocompact, OnePoint.nhds_infty_eq]
          exact tendsto_map.mono_right le_sup_left
        exact c.comp far
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        exact subset_closure (N6_6.pt_mem_half (up t ht))
    have picl : pole ∈ closure half := by
      exact isClosed_closure.mem_of_tendsto (a.mono_right nhdsWithin_le_nhds) (tendsto_nhdsWithin_iff.1 a).2
    have b := (Ge.2 _ picl).tendsto.comp a
    have e : G pole = pole := by
      show T (f pole) = pole
      rw [fpole]
      exact S0
    rw [e] at b
    have c : Tendsto (fun t : ℝ => (g (r + t * I) : OnePoint ℂ)) atTop (𝓝 OnePoint.infty) := by
      refine b.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact (Gpt _ (up t ht)).1
    have d : Tendsto (fun t : ℝ => g (r + t * I)) atTop (cocompact ℂ) := by
      rw [← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
      exact tendsto_comap_iff.2 c
    exact tendsto_norm_cocompact_atTop.comp d
  -- the set joined to the negative ray
  set τ : ℂ → ℂ := fun w => value (T (pt w)) with hτ
  have Tne : ∀ w : ℂ, w ≠ 0 → T (pt w) = pt (τ w) := fun w w0 => by
    refine (N4_5.pt_value' ?_).symm
    intro k
    have := congrArg T k
    rw [hT, turn_turn] at this
    unfold End.turn at this
    split_ifs at this
    · exact OnePoint.coe_ne_infty _ this
    · have ex : exchange pole = pt 0 := by rw [← N17_2Ends.exchange_pt_zero, N3_2.exchange_exchange]
      rw [ex] at this
      exact w0 (OnePoint.coe_injective this)
  have τc : ∀ w : ℂ, w ≠ 0 → ContinuousAt τ w := fun w w0 => by
    rw [ContinuousAt, OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff]
    have a : Tendsto (fun y => T (pt y)) (𝓝 w) (𝓝 (T (pt w))) := (mT.cont.comp OnePoint.continuous_coe).tendsto w
    rw [Tne w w0] at a
    exact a.congr' ((eventually_ne_nhds w0).mono fun y hy => Tne y hy)
  have τinj : ∀ w w', w ≠ 0 → w' ≠ 0 → τ w = τ w' → w = w' := fun w w' w0 w0' e => by
    have : T (pt w) = T (pt w') := by rw [Tne w w0, Tne w' w0', e]
    exact OnePoint.coe_injective (mT.bij.1 this)
  have τH : ∀ w ∈ H, τ w ∈ H := fun w hw => by
    have w0 : w ≠ 0 := fun k => by
      have : (0 : ℝ) < w.im := hw
      rw [k] at this
      exact absurd this (by simp)
    have := mT.half.mapsTo (N6_6.pt_mem_half hw)
    rw [Tne w w0] at this
    exact N6_6.mem_of_pt_mem_half this
  set S' : Set ℂ := ρ '' Ioc 0 1 ∪ σ '' Icc 0 1 ∪ χ '' Icc 0 1 with hS'
  have S'H : S' ⊆ H := by
    rintro w ((⟨s, hs, rfl⟩ | ⟨s, -, rfl⟩) | ⟨s, hs, rfl⟩)
    · exact ρim s ⟨hs.1.le, hs.2⟩ hs.1.ne'
    · exact σim s
    · exact χim s hs
  have S'0 : ∀ w ∈ S', w ≠ 0 := fun w hw k => by
    have : 0 < w.im := S'H hw
    rw [k] at this
    simp at this
  have S'A : S' ⊆ Ac := union_subset_union_left _ (union_subset_union_left _ (image_mono Ioc_subset_Icc_self))
  have S'c : IsPreconnected S' := by
    have a : IsPreconnected (ρ '' Ioc 0 1) := isPreconnected_Ioc.image _ (ρc.mono Ioc_subset_Icc_self)
    have b : IsPreconnected (σ '' Icc 0 1) := isPreconnected_Icc.image _ σc
    have c : IsPreconnected (χ '' Icc 0 1) := isPreconnected_Icc.image _ χc
    have m1 : ρ 1 ∈ ρ '' Ioc 0 1 := mem_image_of_mem ρ ⟨zero_lt_one, le_rfl⟩
    refine IsPreconnected.union (χ 0) (Or.inr ⟨1, o1, σ1⟩) ⟨0, o0, rfl⟩ ?_ c
    exact IsPreconnected.union (ρ 1) m1 ⟨0, o0, σ0⟩ a b
  set S : Set ℂ := τ '' S' with hSdef
  have Sc : IsPreconnected S := S'c.image _ fun w hw => (τc w (S'0 w hw)).continuousWithinAt
  have SH : S ⊆ H := by
    rintro _ ⟨w, hw, rfl⟩
    exact τH w (S'H hw)
  have Sd : Disjoint S (g '' H) := by
    rw [disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ ⟨y, hy, e⟩
    have a : T (f (pt y)) = T (pt w) := by
      rw [Tne w (S'0 w hw), ← e]
      exact (Gpt y hy).1
    have b : pt w ∈ U := by
      rw [← mT.bij.1 a]
      exact fe.1.2.2.1.mapsTo (N6_6.pt_mem_half hy)
    rw [Ue] at b
    refine connectedComponentIn_subset _ _ b ?_
    rw [trimKe]
    exact Or.inr (ptA _ (S'A hw))
  have χ1S : χ 1 ∈ S' := Or.inr ⟨1, o1, rfl⟩
  have w1S : w1 ∈ S := ⟨χ 1, χ1S, by simp only [hτ, hw1, tipA]⟩
  have ρ00 : ρ 0 ≠ 0 := by
    rw [ρ0e]
    exact mul_ne_zero lne (by exact_mod_cast c00)
  obtain ⟨a, a0, ha⟩ : ∃ a : ℝ, a < 0 ∧ τ (ρ 0) = a := by
    obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := startNeg
    have x0 : x < 0 := hx
    have e' : T (R.run 0) = pt x := by rw [← e, hT, turn_turn]; rfl
    have pr : pt (ρ 0) = dilation l (R.run 0) := ptρ 0 o0
    rcases show J₀.e = .bottom ∨ J₀.e ≠ .bottom from em _ with b | b
    · have Tid : ∀ p, T p = p := fun p => by rw [hT, End.turn, if_pos b]; rfl
      refine ⟨l * x, mul_neg_of_pos_of_neg l0' x0, ?_⟩
      have : T (pt (ρ 0)) = pt ((l * x : ℝ) : ℂ) := by
        rw [Tid, pr, ← Tid (R.run 0), e', chart_dil_pt, ofReal_mul]
      simp only [hτ, this]
      rfl
    · have Tex : ∀ p, T p = exchange p := fun p => by rw [hT, End.turn, if_neg b]
      refine ⟨x / l, div_neg_of_neg_of_pos x0 l0', ?_⟩
      have R0 : R.run 0 = pt ((-x⁻¹ : ℝ) : ℂ) := by
        rw [← exchange_real x0.ne, ← Tex, ← e', hT, turn_turn]
      have : T (pt (ρ 0)) = pt ((x / l : ℝ) : ℂ) := by
        rw [Tex, pr, R0, chart_dil_pt, ← ofReal_mul,
          exchange_real (mul_ne_zero l0'.ne' (neg_ne_zero.2 (inv_ne_zero x0.ne)))]
        congr 2
        field_simp
      simp only [hτ, this]
      rfl
  have aS : (a : ℂ) ∈ closure S := by
    have cl : ρ 0 ∈ closure (ρ '' Ioc 0 1) := by
      have : ContinuousWithinAt ρ (Ioc 0 1) 0 := (ρc 0 o0).mono Ioc_subset_Icc_self
      refine this.mem_closure_image ?_
      rw [closure_Ioc zero_ne_one]
      exact left_mem_Icc.2 zero_le_one
    rw [← ha]
    have := (τc _ ρ00).continuousWithinAt.mem_closure_image cl
    exact closure_mono (image_mono (subset_union_left.trans subset_union_left)) this
  have order := launch_after gd gi gm (x1 := 0) (x2 := r) h2 hinf h1' Sc SH Sd w1S a0 aS
  have rne : r ≠ 0 := fun k => by
    have : J₀.e.turn (pt 0) = midTip J₀ J₁ .redraw z := by
      show T (pt 0) = _
      rw [← fr, k, ofReal_zero, f0t]
    exact endH J₀.e (this ▸ tipH)
  exact ⟨f, r, lt_of_le_of_ne order rne.symm, fe, f0t, fpole, fr⟩

end Choice

end IGBlueprint.Lib.N11_4
