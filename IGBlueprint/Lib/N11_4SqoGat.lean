import IGBlueprint.Lib.N11_4SqoLin
import IGBlueprint.Lib.N11_4SqqPln
import IGBlueprint.Lib.N11_4SqiUnl
import IGBlueprint.Lib.N11_4RrdOrd
import IGBlueprint.Lib.N11_4ScwFrt

/-! # Node 11.4, `FitStep`: the gate in the lane

`Sit` (`N11_4SqqPln`): the lane with its wall, its middle, the path and the domain. `ord`: on one side of the launch point the points of the path come before the points of
the middle, and before the points of the wall off the path. `in_mid`: a rectangle off the banks from the middle to the wall or the path lies in the domain.
`in_wall`: the same from a visible point of the wall, if nothing is known of the middle. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqo
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw
open IGBlueprint.Lib.N11_4Sqq (Sit hat)
open IGBlueprint.Lib.N7_3Fin (realPt_mem realPt_zero)

theorem real_not (r : ℝ) : realPt r ∉ half := N15_1.pt_notMem_half (Complex.ofReal_im r)
theorem pole_not : pole ∉ half := N17_2Comp.pole_not_mem_half
theorem pole_cl : pole ∈ closure half := N17_2Chart.pole_mem

/-- Two disjoint connected sets off a region are not linked on its boundary; one point is the pole. -/
theorem unlinked_pole {f : SphereMap} {O : Region} (hf : Extended f half O) {A B : Set Sph} (hA : IsClosed A) (hAc : IsPreconnected A) (hAO : Disjoint A O)
    (hBc : IsPreconnected B) (hBO : Disjoint B O) (hAB : Disjoint A B) {y₁ y₂ y₃ : ℝ} (h12 : y₁ < y₂) (h23 : y₂ < y₃) (m1 : f (realPt y₁) ∈ A)
    (m2 : f (realPt y₂) ∈ B) (m3 : f (realPt y₃) ∈ A) (m4 : f pole ∈ B) : False := by
  obtain ⟨X, hX3, hX0⟩ : ∃ X : ℝ, y₃ < X ∧ 0 < X := ⟨max y₃ 0 + 1, by linarith [le_max_left y₃ 0], by linarith [le_max_right y₃ 0]⟩
  have hb : ∀ {y : ℝ}, y < X → (f ∘ N16_1Fin.turn (-X⁻¹)) (realPt (X - y)⁻¹) = f (realPt y) := fun {y} hy => by
    show f (N16_1Fin.turn (-X⁻¹) (realPt (X - y)⁻¹)) = _
    rw [IGBlueprint.R11w.Rrd.flip_real (inv_ne_zero (sub_pos.2 hy).ne'), inv_inv, neg_sub, sub_add_cancel]
  have h0 : (f ∘ N16_1Fin.turn (-X⁻¹)) (realPt 0) = f pole := by
    show f (N16_1Fin.turn (-X⁻¹) (realPt 0)) = _
    rw [realPt_zero, N16_1Fin.turn_zero]
  refine N11_4Sqi.unlinked ((N16_1Fin.mob_turn (-X⁻¹)).pre hf) hA hAc hAO hBc hBO hAB (y₁ := 0) (y₂ := (X - y₁)⁻¹) (y₃ := (X - y₂)⁻¹) (y₄ := (X - y₃)⁻¹)
    (inv_pos.2 (by linarith)) ?_ ?_ ?_ ?_ ?_ ?_
  · exact (inv_lt_inv₀ (by linarith) (by linarith)).2 (by linarith)
  · exact (inv_lt_inv₀ (by linarith) (by linarith)).2 (by linarith)
  · rw [h0]; exact m4
  · rw [hb (by linarith)]; exact m1
  · rw [hb (by linarith)]; exact m2
  · rw [hb hX3]; exact m3

/-- The preimage of a connected set under a chart which is one to one on the closed half plane. -/
theorem pre_conn {φ : SphereMap} (hc : ContinuousOn φ (closure half)) (hi : InjOn φ (closure half)) {S : Set Sph} (hS : IsPreconnected S) (hs : S ⊆ φ '' closure half) :
    IsPreconnected (closure half ∩ φ ⁻¹' S) := by
  let f : closure half → Sph := fun p => φ p
  have : CompactSpace (closure half) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  have hf : Continuous f := hc.domRestrict
  have hE := hf.isClosedEmbedding (fun a b e => Subtype.ext (hi a.2 b.2 e))
  have e1 : f '' (f ⁻¹' S) = S := image_preimage_eq_of_subset fun p hp => by obtain ⟨q, hq, e⟩ := hs hp; exact ⟨⟨q, hq⟩, e⟩
  have h1 : IsPreconnected (f ⁻¹' S) := hE.isInducing.isPreconnected_image.1 (e1.symm ▸ hS)
  have e2 : closure half ∩ φ ⁻¹' S = Subtype.val '' (f ⁻¹' S) := by
    ext p; exact ⟨fun h => ⟨⟨p, h.1⟩, h.2, rfl⟩, by rintro ⟨q, hq, rfl⟩; exact ⟨q.2, hq⟩⟩
  rw [e2]
  exact h1.image _ continuous_subtype_val.continuousOn

variable {t : Side} {φ : SphereMap} {V R : Region} {W X P : Set Sph}

theorem R_off (S : Sit t φ V W X P R) : R ⊆ half \ (W ∪ X ∪ P) := N11_4Ssn.comp_sub S.region

theorem line_off (S : Sit t φ V W X P R) {p : Sph} (hp : p ∈ closure half) (h : p ∉ half) : φ p ∉ R := fun k => N77_3Fin.Sup.ext_out S.chart hp h (S.rsub k)

theorem side_cases (t : Side) (x : ℝ) : t.sign * x = x ∨ t.sign * x = -x := by cases t <;> simp [Side.sign]

/-- **The path comes first.** -/
theorem ord (S : Sit t φ V W X P R) {f : SphereMap} (hf : Extended f half R) (h0 : f (pt 0) ∈ P) (hp : f pole = φ pole) {ra rb ρ : ℝ} (ha : f (realPt ra) = φ (realPt ρ))
    (hρ : t.sign * ρ < 0 ∨ 0 < t.sign * ρ ∧ φ (realPt ρ) ∉ P) (hb : f (realPt rb) ∈ P) (s : Side) (sa : 0 < s.sign * ra) :
    s.sign * rb < s.sign * ra := by
  by_contra hn
  have hcl : f (realPt ra) ∈ closure R := ((hf.2 _ (realPt_mem ra)).mono subset_closure).mem_closure (realPt_mem ra) hf.1.2.2.1.mapsTo
  -- the connected set from `ra` to the goal
  obtain ⟨B, Bc, Bs, BP, Ba, Bp⟩ : ∃ B : Set Sph, IsPreconnected B ∧ (∀ p ∈ B, p ∉ R) ∧ (∀ p ∈ B, p ∉ P) ∧ f (realPt ra) ∈ B ∧ f pole ∈ B := by
    rcases hρ with hρ | ⟨hρ, hρP⟩
    · refine ⟨φ '' S.bk, S.bk_conn.image φ (S.cont.mono fun p hp => (S.bk_sub hp).1), ?_, ?_, ha ▸ ⟨_, Or.inr ⟨ρ, hρ, rfl⟩, rfl⟩, hp ▸ ⟨_, Or.inl rfl, rfl⟩⟩
      · rintro _ ⟨p, hp, rfl⟩
        refine line_off S (S.bk_sub hp).1 ?_
        rcases hp with rfl | ⟨r, -, rfl⟩
        exacts [pole_not, real_not r]
      · rintro _ ⟨p, hp, rfl⟩ k
        exact (S.bk_sub hp).2 ⟨(S.bk_sub hp).1, k⟩
    · set E : Set Sph := insert pole {p : Sph | ∃ r : ℝ, t.sign * ρ ≤ t.sign * r ∧ p = realPt r} with hE
      have Eh : E ⊆ closure half := by
        rintro _ (rfl | ⟨r, -, rfl⟩)
        exacts [pole_cl, realPt_mem r]
      have Ec : IsPreconnected E := by
        have e : {p : Sph | ∃ r : ℝ, t.sign * ρ ≤ t.sign * r ∧ p = realPt r} = realPt '' {r | t.sign * ρ ≤ t.sign * r} := by
          ext p; exact ⟨fun ⟨r, h1, h2⟩ => ⟨r, h1, h2.symm⟩, fun ⟨r, h1, h2⟩ => ⟨r, h1, h2.symm⟩⟩
        have c1 : IsPreconnected {r : ℝ | t.sign * ρ ≤ t.sign * r} := by
          cases t <;> simp only [Side.sign, neg_mul, one_mul, neg_le_neg_iff]
          · exact isPreconnected_Iic
          · exact isPreconnected_Ici
        refine IsPreconnected.subset_closure (s := {p : Sph | ∃ r : ℝ, t.sign * ρ ≤ t.sign * r ∧ p = realPt r}) (by rw [e]; exact c1.image _ real_cont.continuousOn)
          (subset_insert _ _) (insert_subset ?_ subset_closure)
        refine mem_closure_iff_nhds.2 fun T hT => ?_
        obtain ⟨O, hO, OT⟩ : ∃ O ∈ 𝓝 pole, O ⊆ T ∩ {p | ∀ r : ℝ, p = realPt r → |ρ| < |r|} := by
          refine ⟨T ∩ {p | ∀ r : ℝ, p = realPt r → |ρ| < |r|}, inter_mem hT ?_, subset_rfl⟩
          have c2 : IsClosed (pt '' Metric.closedBall (0 : ℂ) |ρ|) := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
          refine mem_of_superset (c2.isOpen_compl.mem_nhds (by rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty z e)) fun p hp r e => ?_
          by_contra hn
          exact hp ⟨(r : ℂ), by rw [mem_closedBall_zero_iff, Complex.norm_real]; exact not_lt.1 hn, e.symm⟩
        have h2 := N11_4Sqq.pole_cl (c := t.sign) (by cases t <;> simp [Side.sign])
        obtain ⟨p, hp, r, hr, rfl⟩ := mem_closure_iff_nhds.1 h2 O hO
        refine ⟨_, (OT hp).1, r, ?_, rfl⟩
        have h3 := (OT hp).2 r rfl
        have h4 : |r| = t.sign * r := by
          rcases side_cases t r with h | h
          · rw [h] at hr ⊢; exact abs_of_pos hr
          · rw [h] at hr ⊢; exact abs_of_neg (by linarith)
        rw [h4] at h3
        refine le_trans ?_ h3.le
        rcases side_cases t ρ with h | h
        · rw [h]; exact le_abs_self _
        · rw [h]; exact neg_le_abs _
      refine ⟨φ '' E, Ec.image φ (S.cont.mono Eh), ?_, ?_, ha ▸ ⟨_, Or.inr ⟨ρ, le_rfl, rfl⟩, rfl⟩, hp ▸ ⟨_, Or.inl rfl, rfl⟩⟩
      · rintro _ ⟨p, hp, rfl⟩
        refine line_off S (Eh hp) ?_
        rcases hp with rfl | ⟨r, -, rfl⟩
        exacts [pole_not, real_not r]
      · rintro _ ⟨p, rfl | ⟨r, hr, rfl⟩, rfl⟩ k
        · exact S.far k
        · rcases hr.eq_or_lt with h | h
          · have : ρ = r := by rcases side_cases t 1 with e | e <;> rw [mul_one] at e <;> rw [e] at h <;> linarith
            exact hρP (this ▸ k)
          · exact S.no_link hρ h k hρP (ha ▸ hcl)
  have Ph : Disjoint P R := disjoint_left.2 fun p h1 h2 => (R_off S h2).2 (Or.inr h1)
  have hne : ra ≠ rb := fun h => BP _ Ba (h ▸ hb)
  have dAB : Disjoint P B := disjoint_left.2 fun p h1 h2 => BP p h2 h1
  have dBR : Disjoint B R := disjoint_left.2 Bs
  rw [← realPt_zero] at h0
  rcases side_cases s 1 with e | e <;> rw [mul_one] at e <;> rw [e] at hn sa
  · exact unlinked_pole hf S.closed S.conn Ph Bc dBR dAB (by linarith) (lt_of_le_of_ne (by linarith) hne) h0 Ba hb Bp
  · exact unlinked_pole hf S.closed S.conn Ph Bc dBR dAB (lt_of_le_of_ne (by linarith) hne.symm) (by linarith) hb Ba h0 Bp

end IGBlueprint.Lib.N11_4Sqo
