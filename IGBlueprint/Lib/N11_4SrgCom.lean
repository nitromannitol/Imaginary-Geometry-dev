import IGBlueprint.Lib.N11_4SqqSea
import IGBlueprint.Lib.N11_4SqnFce
import IGBlueprint.Lib.N11_4ChartChange

/-! # Node 11.4, the middle of a walk, the first end: a boundary curve of the domain is seen in order

Common lemmas for the parts `OrderStep₀`, `OrderStepBox`, `OrderStepFree` (A5, A6, A7).
`Cmp`: a chart `f` of the domain `R` is compared with an injective chart `φ` of a larger domain `V`, at points `T` of the boundary near which the two domains
agree (`near`). Each point of `φ '' T` is then the value of `f` at exactly one point (`uniq`), and `f` sees an interval of the line of `φ` on an interval of
its line, in the same order (`line`). `spread`: agreement at one point of a connected set of the boundary off the path gives agreement at all.
`Sit.order`: the lane of a state whose path begins along the wall: the whole other bank, the end point and the first run of the path are seen in order. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Srg
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sqq
open IGBlueprint.Lib.N7_3Fin (realPt_mem)
open IGBlueprint.Lib.N11_4Sqn (real_cont track)

/-! ### Two charts -/

structure Cmp (f φ : SphereMap) (R V : Region) (T : Set Sph) : Prop where
  hf : Extended f half R
  hR : R ⊆ half
  hφ : Extended φ half V
  hV : V ⊆ half
  inj : InjOn φ (closure half)
  sub : R ⊆ V
  cl : T ⊆ closure half
  near : ∀ p ∈ T, ∀ᶠ z in 𝓝[half] p, φ z ∈ R
  off : ∀ p ∈ T, φ p ∉ R

namespace Cmp
variable {f φ : SphereMap} {R V : Region} {T : Set Sph} (H : Cmp f φ R V T)
include H

/-- The change of charts, with one value for each point of `T`. -/
theorem lift : ∃ ψ : SphereMap, ContinuousOn ψ T ∧ MapsTo ψ T (closure half) ∧ (∀ p ∈ T, f (ψ p) = φ p) ∧
    ∀ q ∈ closure half, ∀ p ∈ T, f q = φ p → q = ψ p := by
  have hd : ∀ z, pt z ∈ half ∩ φ ⁻¹' R → DifferentiableAt ℂ (localCoord φ) z := fun z hz =>
    H.hφ.1.2.2.2.2 z hz.1 fun h => N17_2Comp.pole_not_mem_half (h ▸ H.hR hz.2)
  obtain ⟨ψ, c, e, m, m', -⟩ := chart_change H.hf H.hR H.hφ.2 hd H.cl H.near
  refine ⟨ψ, c.mono subset_union_left, m', fun p hp => e (Or.inl hp), fun q hq p hp hqp => ?_⟩
  have : (𝓝[half] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hq
  have ex : ∀ w ∈ half, ∃ u ∈ half, φ u = f w := fun w hw => by
    have h1 : f w ∈ φ '' half := by rw [H.hφ.1.2.2.1.image_eq]; exact H.sub (H.hf.1.2.2.1.mapsTo hw)
    exact h1
  choose! u u1 u2 using ex
  have uA : ∀ w ∈ half, u w ∈ half ∩ φ ⁻¹' R := fun w hw => ⟨u1 w hw, by show φ (u w) ∈ R; rw [u2 w hw]; exact H.hf.1.2.2.1.mapsTo hw⟩
  have t1 : Tendsto (fun w => φ (u w)) (𝓝[half] q) (𝓝 (φ p)) := by
    rw [← hqp]
    refine Tendsto.congr' ?_ ((H.hf.2 q hq).mono subset_closure)
    filter_upwards [self_mem_nhdsWithin] with w hw using (u2 w hw).symm
  have t2 : Tendsto u (𝓝[half] q) (𝓝 p) := by
    have K : IsCompact (closure half : Set Sph) := isClosed_closure.isCompact
    refine tendsto_nhds.2 fun O hO hpO => ?_
    have h1 : IsClosed (φ '' (closure half \ O)) := ((K.diff hO).image_of_continuousOn (H.hφ.2.mono sdiff_subset)).isClosed
    have h2 : φ p ∉ φ '' (closure half \ O) := by
      rintro ⟨y, hy, e'⟩
      exact hy.2 (H.inj hy.1 (H.cl hp) e' ▸ hpO)
    filter_upwards [t1 (h1.isOpen_compl.mem_nhds h2), self_mem_nhdsWithin] with w hw hw'
    by_contra k
    exact hw ⟨u w, ⟨subset_closure (u1 w hw'), k⟩, rfl⟩
  have t3 : Tendsto (fun w => ψ (u w)) (𝓝[half] q) (𝓝 (ψ p)) := by
    refine (c p (Or.inl hp)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨t2, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with w hw using Or.inr (uA w hw)
  have t4 : Tendsto (fun w => ψ (u w)) (𝓝[half] q) (𝓝 q) := by
    refine Tendsto.congr' ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact H.hf.1.2.2.1.injOn hw (m (uA w hw)) (((e (Or.inr (uA w hw))).trans (u2 w hw)).symm)
  exact tendsto_nhds_unique t4 t3

/-- **An interval of the line of `φ` is seen on the line of `f` in the same order**, each point once. -/
theorem line {J : Set ℝ} (hJ : J.OrdConnected) (hT : ∀ r ∈ J, realPt r ∈ T) (hp : ∀ r ∈ J, f pole ≠ φ (realPt r)) :
    ∃ ρ : ℝ → ℝ, ContinuousOn ρ J ∧ StrictMonoOn ρ J ∧ (∀ r ∈ J, f (realPt (ρ r)) = φ (realPt r)) ∧
      ∀ q ∈ closure half, ∀ r ∈ J, f q = φ (realPt r) → q = realPt (ρ r) := by
  obtain ⟨ψ, c, m, e, u⟩ := H.lift
  have ex : ∀ r ∈ J, ∃ y : ℝ, ψ (realPt r) = realPt y := fun r hr => by
    have h1 := m (hT r hr)
    have h2 := e _ (hT r hr)
    rcases two_cases h1 (fun h => H.off _ (hT r hr) (h2 ▸ H.hf.1.2.2.1.mapsTo h)) with k | k
    · exact absurd (k ▸ h2) (hp r hr)
    · exact k
  choose! ρ hρ using ex
  have cρ : ContinuousOn ρ J := by
    have h1 : ContinuousOn (fun r => (value (ψ (realPt r))).re) J := Complex.continuous_re.comp_continuousOn
      (value_cont.comp (c.comp real_cont.continuousOn fun r hr => hT r hr) fun r hr => by
        show ψ (realPt r) ≠ pole
        rw [hρ r hr]; exact OnePoint.coe_ne_infty _)
    refine h1.congr fun r hr => ?_
    show ρ r = (value (ψ (realPt r))).re
    rw [hρ r hr]; rfl
  have eρ : ∀ r ∈ J, f (realPt (ρ r)) = φ (realPt r) := fun r hr => by rw [← hρ r hr]; exact e _ (hT r hr)
  have uρ : ∀ q ∈ closure half, ∀ r ∈ J, f q = φ (realPt r) → q = realPt (ρ r) := fun q hq r hr h => by rw [← hρ r hr]; exact u q hq _ (hT r hr) h
  have ri : ∀ a b : ℝ, realPt a = realPt b → a = b := fun a b h => Complex.ofReal_injective (OnePoint.coe_injective h)
  have iφ : InjOn (fun r => φ (realPt r)) J := fun a ha b hb h => ri _ _ (H.inj (realPt_mem a) (realPt_mem b) h)
  have iρ : InjOn ρ J := fun a ha b hb h => iφ ha hb (by show φ _ = φ _; rw [← eρ a ha, ← eρ b hb, h])
  refine ⟨ρ, cρ, fun a ha b hb hab => ?_, eρ, uρ⟩
  have sI : Icc a b ⊆ J := hJ.out ha hb
  rcases (cρ.mono sI).strictMonoOn_of_injOn_Icc' hab.le (iρ.mono sI) with k | k
  · exact k ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  exfalso
  obtain ⟨x, hx⟩ := exists_between hab
  have sO : Ioo a b ⊆ J := Ioo_subset_Icc_self.trans sI
  obtain ⟨y, y', ξ, h1, h2, h3⟩ := track H.hf H.hR H.hφ H.hV (hp x (sO hx)) (H.near _ (hT x (sO hx))) (Ioo_mem_nhds hx.1 hx.2)
    (fun r hr => H.off _ (hT r (sO hr))) (iφ.mono sO)
  obtain ⟨v, hv⟩ := exists_between h1
  obtain ⟨v', hv'⟩ := exists_between hv.2
  have mv : v ∈ Ioo y y' := hv
  have mv' : v' ∈ Ioo y y' := ⟨hv.1.trans hv'.1, hv'.2⟩
  have r1 : ∀ w ∈ Ioo y y', ρ (ξ w) = w := fun w hw => (ri _ _ (uρ _ (realPt_mem w) _ (sO (h3 w hw).1) (h3 w hw).2)).symm
  have := k (Ioo_subset_Icc_self (h3 v mv).1) (Ioo_subset_Icc_self (h3 v' mv').1) (h2 mv mv' hv'.1)
  rw [r1 v mv, r1 v' mv'] at this
  exact lt_asymm this hv'.1

end Cmp

/-- **Along a connected set of the boundary off `K`** a component of the rest which comes to one point has all points near each point. -/
theorem spread {K S : Set Sph} (hK : IsClosed K) (hS : IsPreconnected S) (hSc : S ⊆ closure half) (hSK : ∀ p ∈ S, p ∉ K) {q b : Sph} (hb : b ∈ S)
    (h : b ∈ closure (connectedComponentIn (half \ K) q)) {p : Sph} (hp : p ∈ S) : connectedComponentIn (half \ K) q ∈ 𝓝[half] p := by
  set C := connectedComponentIn (half \ K) q with hC
  let u : Set Sph := interior (C ∪ halfᶜ)
  let v : Set Sph := interior (Cᶜ ∪ halfᶜ)
  have hu : ∀ p ∈ S, p ∈ closure C → p ∈ u := fun p hp hc => by
    have h1 := N11_4Tff.comp_nhds hK hc (hSK p hp)
    rw [mem_interior_iff_mem_nhds]
    obtain ⟨O, hO, hO'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
    exact mem_of_superset hO fun y hy => by
      by_cases hy' : y ∈ half
      · exact Or.inl (hO' ⟨hy, hy'⟩)
      · exact Or.inr hy'
  have hv : ∀ p, p ∉ closure C → p ∈ v := fun p hp => by
    rw [mem_interior_iff_mem_nhds]
    exact mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hp) fun y hy => Or.inl fun h => hy (subset_closure h)
  have hin : p ∈ u := by
    by_contra hn
    obtain ⟨p', hp', hpu, hpv⟩ := hS u v isOpen_interior isOpen_interior
      (fun p hp => (em (p ∈ closure C)).imp (hu p hp) (hv p)) ⟨b, hb, hu b hb h⟩ ⟨p, hp, hv _ fun k => hn (hu _ hp k)⟩
    obtain ⟨y, hy, hyh⟩ := mem_closure_iff.1 (hSc hp') (u ∩ v) (isOpen_interior.inter isOpen_interior) ⟨hpu, hpv⟩
    rcases interior_subset hy.1 with h1 | h1
    · rcases interior_subset hy.2 with h2 | h2
      · exact h2 h1
      · exact h2 hyh
    · exact h1 hyh
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨_, mem_interior_iff_mem_nhds.1 hin, ?_⟩
  rintro y ⟨h1 | h1, h2⟩
  · exact h1
  · exact absurd h2 h1

/-! ### The lane of a state -/

theorem sign_sq (t : Side) : t.sign * t.sign = 1 := by cases t <;> norm_num [Side.sign, Side.select]

/-- The points of the line up to `r₁` on the side `t`, with the goal. -/
def bk (t : Side) (r₁ : ℝ) : Set Sph := insert pole {p | ∃ r : ℝ, r ≤ r₁ ∧ p = realPt (t.sign * r)}

theorem bk_cl (t : Side) (r₁ : ℝ) : bk t r₁ ⊆ closure half := by
  rintro p (rfl | ⟨r, -, rfl⟩)
  exacts [N17_2Chart.pole_mem, realPt_mem _]

theorem bk_conn (t : Side) (r₁ : ℝ) : IsPreconnected (bk t r₁) := by
  have e : {p : Sph | ∃ r : ℝ, r ≤ r₁ ∧ p = realPt (t.sign * r)} = (fun r : ℝ => realPt (t.sign * r)) '' Iic r₁ := by
    ext p; exact exists_congr fun r => and_congr_right fun _ => eq_comm
  have c : Continuous fun r : ℝ => realPt (t.sign * r) := real_cont.comp (continuous_const.mul continuous_id)
  have h2 : IsPreconnected {p : Sph | ∃ r : ℝ, r ≤ r₁ ∧ p = realPt (t.sign * r)} := by rw [e]; exact isPreconnected_Iic.image _ c.continuousOn
  refine h2.subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
  -- only the points far out are used
  have h1 : Tendsto (fun n : ℕ => realPt (t.sign * (min r₁ 0 - n))) atTop (𝓝 pole) := by
    have h1 : Tendsto (fun n : ℕ => ((t.sign * (min r₁ 0 - n) : ℝ) : ℂ)) atTop (coclosedCompact ℂ) := by
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      have h3 : (fun n : ℕ => ‖((t.sign * (min r₁ 0 - n) : ℝ) : ℂ)‖) = fun n : ℕ => (n : ℝ) + -min r₁ 0 := by
        funext n
        have a : |t.sign| = 1 := by cases t <;> norm_num [Side.sign, Side.select]
        have b : min r₁ 0 - (n : ℝ) ≤ 0 := by linarith [min_le_right r₁ 0, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, a, one_mul, abs_of_nonpos b]; ring
      rw [h3]
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact OnePoint.tendsto_coe_infty.comp h1
  exact mem_closure_of_tendsto h1 (Eventually.of_forall fun n => ⟨min r₁ 0 - n, by linarith [min_le_left r₁ 0, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)], rfl⟩)

section
variable {t : Side} {f φ : SphereMap} {V R : Region} {W X P P₂ : Set Sph} {r₁ : ℝ}

/-- **The lane and the domain agree along the other bank, the end point and the first run of the path**, which lies on the line; `P₂` is the rest of the path. -/
theorem cmp_of (S : Sit t φ V W X P R) (hf : Extended f half R) (hc : IsClosed P₂) (hs : P₂ ⊆ P) (hP : ∀ p ∈ P, p ∈ V → p ∈ P₂)
    (hm : ∀ r ≤ r₁, φ (realPt (t.sign * r)) ∉ P₂) : Cmp f φ R V (bk t r₁) := by
  have hVK : V ⊆ half \ (W ∪ X) := N11_4Ssn.comp_sub S.comp
  set K : Set Sph := hat φ P₂ with hKd
  have hK : IsClosed K := S.cont.preimage_isClosed_of_isClosed isClosed_closure hc
  have hKn : ∀ p ∈ bk t r₁, p ∉ K := by
    rintro p (rfl | ⟨r, hr, rfl⟩) h
    exacts [S.far (hs h.2), hm r hr h.2]
  set Aa : Set Sph := half ∩ φ ⁻¹' R with hAa
  have eA : φ '' Aa = R := by rw [hAa, image_inter_preimage, S.image_half]; exact inter_eq_right.2 S.rsub
  have hpA : pole ∈ closure Aa := S.cl_of inter_subset_left N17_2Chart.pole_mem (by rw [eA]; exact S.goal)
  have offR : ∀ p, p ∈ W ∪ X ∪ P → p ∉ R := fun p hp h => (N11_4Ssn.comp_sub S.region h).2 hp
  have hAK : Aa ⊆ half \ K := fun p hp => ⟨hp.1, fun h => offR _ (Or.inr (hs h.2)) hp.2⟩
  obtain ⟨a, ha⟩ : Aa.Nonempty := by
    by_contra k
    rw [not_nonempty_iff_eq_empty.1 k, closure_empty] at hpA; exact hpA
  have cA : IsPreconnected Aa := by
    let g : closure half → Sph := fun p => φ p
    have : CompactSpace (closure half) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
    have hE := (S.cont.domRestrict : Continuous g).isClosedEmbedding (fun a b e => Subtype.ext (S.inj a.2 b.2 e))
    have e1 : g '' (g ⁻¹' R ∩ {p | (p : Sph) ∈ half}) = R := by
      ext q; constructor
      · rintro ⟨p, hp, rfl⟩; exact hp.1
      · intro hq; rw [← eA] at hq; obtain ⟨p, hp, rfl⟩ := hq
        exact ⟨⟨p, subset_closure hp.1⟩, ⟨hp.2, hp.1⟩, rfl⟩
    have h1 : IsPreconnected (g ⁻¹' R ∩ {p | (p : Sph) ∈ half}) := hE.isInducing.isPreconnected_image.1 (e1.symm ▸ N11_4Ssn.comp_conn S.region)
    have e2 : Aa = Subtype.val '' (g ⁻¹' R ∩ {p : closure half | (p : Sph) ∈ half}) := by
      ext p; constructor
      · exact fun h => ⟨⟨p, subset_closure h.1⟩, ⟨h.2, h.1⟩, rfl⟩
      · rintro ⟨q, hq, rfl⟩; exact ⟨hq.2, hq.1⟩
    rw [e2]; exact h1.image _ continuous_subtype_val.continuousOn
  set C := connectedComponentIn (half \ K) a with hCd
  have aC : a ∈ C := mem_connectedComponentIn (hAK ha)
  have hCs : C ⊆ half \ K := connectedComponentIn_subset _ _
  have h1 : Aa ⊆ C := cA.subset_connectedComponentIn ha hAK
  have h2 : C ⊆ Aa := by
    have : φ '' C ⊆ R := by
      refine N11_4Ssn.comp_max S.region (isPreconnected_connectedComponentIn.image φ (S.cont.mono fun p hp => subset_closure (hCs hp).1)) ?_ ⟨_, mem_image_of_mem φ aC, ha.2⟩
      rintro _ ⟨p, hp, rfl⟩
      have k := hVK (S.image_half ▸ mem_image_of_mem φ (hCs hp).1)
      exact ⟨k.1, fun h => h.elim k.2 fun h => (hCs hp).2 ⟨subset_closure (hCs hp).1, hP _ h (S.image_half ▸ mem_image_of_mem φ (hCs hp).1)⟩⟩
    exact fun p hp => ⟨(hCs hp).1, this (mem_image_of_mem φ hp)⟩
  refine ⟨hf, S.rsub.trans S.sub, S.chart, S.sub, S.inj, S.rsub, bk_cl _ _, fun p hp => ?_, ?_⟩
  · filter_upwards [spread hK (bk_conn t r₁) (bk_cl _ _) hKn (Or.inl rfl) (closure_mono h1 hpA) hp] with y hy using (h2 hy).2
  · rintro p (rfl | ⟨r, -, rfl⟩)
    · intro h
      have := (S.sub (S.rsub h))
      obtain ⟨p, hp, e⟩ := S.image_half.symm ▸ S.rsub h
      exact N17_2Comp.pole_not_mem_half (S.inj (subset_closure hp) N17_2Chart.pole_mem e ▸ hp)
    · refine offR _ (Or.inl ?_)
      rcases lt_or_ge (t.sign * (t.sign * r)) 0 with h | h
      exacts [Or.inr (S.opp _ h), Or.inl (S.own _ h)]

/-- **The other bank, the end point and the first run of the path are seen in order**, on the other side of the line, each point once, and nothing else is seen
beyond them. The clock `r` runs from the goal along the other bank to the end point `0` and along the first run up to `r₁`. -/
theorem order (S : Sit t φ V W X P R) (hf : Extended f half R) (hg : f pole = φ pole) (hc : IsClosed P₂) (hs : P₂ ⊆ P) (hP : ∀ p ∈ P, p ∈ V → p ∈ P₂)
    (hm : ∀ r ≤ r₁, φ (realPt (t.sign * r)) ∉ P₂) (h0 : f (pt 0) ∈ P₂) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Iic r₁) ∧ StrictMonoOn g (Iic r₁) ∧ (∀ r ≤ r₁, g r < 0) ∧
      (∀ r ≤ r₁, f (realPt (t.sign * g r)) = φ (realPt (t.sign * r))) ∧
      (∀ q ∈ closure half, ∀ r ≤ r₁, f q = φ (realPt (t.sign * r)) → q = realPt (t.sign * g r)) ∧
      (∀ q ∈ closure half, f q = φ pole → q = pole) ∧ ∀ r ≤ r₁, ∀ y ≤ g r, ∃ r' ≤ r, g r' = y := by
  have H := cmp_of S hf hc hs hP hm
  have s := sign_sq t
  have ri : ∀ a b : ℝ, realPt a = realPt b → a = b := fun a b h => Complex.ofReal_injective (OnePoint.coe_injective h)
  have J₀ : ∀ r : ℝ, t.sign * (t.sign * r) = r := fun r => by rw [← mul_assoc, s, one_mul]
  obtain ⟨ψ, cψ, -, eψ, uψ⟩ := H.lift
  have pp : ψ pole = pole := (uψ pole N17_2Chart.pole_mem pole (Or.inl rfl) hg).symm
  have hJ : ({r : ℝ | t.sign * r ≤ r₁}).OrdConnected := by
    refine ⟨fun a ha b hb c hc => ?_⟩
    have ha : t.sign * a ≤ r₁ := ha
    have hb : t.sign * b ≤ r₁ := hb
    show t.sign * c ≤ r₁
    cases t <;> simp only [Side.sign] at ha hb ⊢ <;> linarith [hc.1, hc.2]
  obtain ⟨ρ, c, m, e, u⟩ := H.line hJ (fun r hr => Or.inr ⟨t.sign * r, hr, by rw [J₀]⟩) (fun r _ h => by
    rw [hg] at h; exact OnePoint.coe_ne_infty _ (S.inj N17_2Chart.pole_mem (realPt_mem r) h).symm)
  have mJ : ∀ {r : ℝ}, r ≤ r₁ → t.sign * r ∈ {r : ℝ | t.sign * r ≤ r₁} := fun {r} hr => by show t.sign * (t.sign * r) ≤ r₁; rw [J₀]; exact hr
  have cg : ContinuousOn (fun r => t.sign * ρ (t.sign * r)) (Iic r₁) :=
    continuousOn_const.mul (c.comp (continuous_const.mul continuous_id).continuousOn fun r hr => mJ hr)
  have mg : StrictMonoOn (fun r => t.sign * ρ (t.sign * r)) (Iic r₁) := fun a ha b hb hab => by
    have h1 := @m _ (mJ ha) _ (mJ hb)
    have h2 := @m _ (mJ hb) _ (mJ ha)
    show t.sign * _ < t.sign * _
    cases t <;> simp only [Side.sign] at h1 h2 ⊢
    · have := h2 (by linarith); linarith
    · have := h1 (by linarith); linarith
  have eg : ∀ r ≤ r₁, f (realPt (t.sign * (t.sign * ρ (t.sign * r)))) = φ (realPt (t.sign * r)) := fun r hr => by rw [J₀]; exact e _ (mJ hr)
  have ug : ∀ q ∈ closure half, ∀ r ≤ r₁, f q = φ (realPt (t.sign * r)) → q = realPt (t.sign * (t.sign * ρ (t.sign * r))) := fun q hq r hr h => by
    rw [J₀]; exact u q hq _ (mJ hr) h
  -- towards the goal the clock runs to infinity
  have far : ∀ M : ℝ, ∃ r ≤ r₁, t.sign * ρ (t.sign * r) < M := by
    intro M
    by_contra k
    push Not at k
    have hseq : Tendsto (fun n : ℕ => realPt (t.sign * (min r₁ 0 - n))) atTop (𝓝[bk t r₁] pole) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => Or.inr ⟨min r₁ 0 - n, by linarith [min_le_left r₁ 0, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)], rfl⟩⟩
      have h1 : Tendsto (fun n : ℕ => ((t.sign * (min r₁ 0 - n) : ℝ) : ℂ)) atTop (coclosedCompact ℂ) := by
        rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        have h3 : (fun n : ℕ => ‖((t.sign * (min r₁ 0 - n) : ℝ) : ℂ)‖) = fun n : ℕ => (n : ℝ) + -min r₁ 0 := by
          funext n
          have a : |t.sign| = 1 := by cases t <;> norm_num [Side.sign, Side.select]
          have b : min r₁ 0 - (n : ℝ) ≤ 0 := by linarith [min_le_right r₁ 0, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, a, one_mul, abs_of_nonpos b]; ring
        rw [h3]
        exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      exact OnePoint.tendsto_coe_infty.comp h1
    have h1 := (cψ pole (Or.inl rfl)).tendsto.comp hseq
    rw [pp] at h1
    set B : Set Sph := pt '' Metric.closedBall 0 (|M| + |t.sign * ρ (t.sign * r₁)|) with hB
    have cB : IsClosed B := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
    have nB : pole ∉ B := by rintro ⟨w, -, hw⟩; exact OnePoint.coe_ne_infty _ hw
    obtain ⟨n, hn⟩ := (h1.eventually (cB.isOpen_compl.mem_nhds nB)).exists
    have hr : min r₁ 0 - (n : ℝ) ≤ r₁ := by linarith [min_le_left r₁ 0, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    refine hn ?_
    show ψ (realPt (t.sign * (min r₁ 0 - n))) ∈ B
    rw [← uψ _ (realPt_mem _) _ (Or.inr ⟨_, hr, rfl⟩) (e _ (mJ hr))]
    refine ⟨_, ?_, rfl⟩
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    have l1 := k _ hr
    have l2 := mg.monotoneOn (mem_Iic.2 hr) (mem_Iic.2 le_rfl) hr
    have a : |t.sign * ρ (t.sign * (min r₁ 0 - n))| = |ρ (t.sign * (min r₁ 0 - n))| := by
      rw [abs_mul, show |t.sign| = 1 by cases t <;> norm_num [Side.sign, Side.select], one_mul]
    rw [← a, abs_le]
    have l2 : t.sign * ρ (t.sign * (min r₁ 0 - n)) ≤ t.sign * ρ (t.sign * r₁) := l2
    constructor
    · linarith [neg_abs_le M, abs_nonneg (t.sign * ρ (t.sign * r₁))]
    · linarith [abs_nonneg M, le_abs_self (t.sign * ρ (t.sign * r₁))]
  have sur : ∀ r ≤ r₁, ∀ y ≤ t.sign * ρ (t.sign * r), ∃ r' ≤ r, t.sign * ρ (t.sign * r') = y := by
    intro r hr y hy
    obtain ⟨a, ha, hay⟩ := far y
    have har : a ≤ r := by
      by_contra k
      exact absurd (mg.monotoneOn (mem_Iic.2 hr) (mem_Iic.2 ha) (not_le.1 k).le) (not_le.2 (hay.trans_le hy))
    obtain ⟨r', h1, h2⟩ := intermediate_value_Icc har (cg.mono fun v hv => mem_Iic.2 (hv.2.trans hr)) ⟨hay.le, hy⟩
    exact ⟨r', h1.2, h2⟩
  refine ⟨fun r => t.sign * ρ (t.sign * r), cg, mg, fun r hr => ?_, eg, ug, fun q hq h => ?_, sur⟩
  · by_contra k
    obtain ⟨r', h1, h2⟩ := sur r hr 0 (not_lt.1 k)
    have h3 := eg r' (h1.trans hr)
    rw [h2, mul_zero, show realPt 0 = pt 0 by simp [realPt]] at h3
    exact hm r' (h1.trans hr) (h3 ▸ h0)
  · rw [uψ q hq pole (Or.inl rfl) h, pp]

end

end IGBlueprint.Lib.N11_4Srg
