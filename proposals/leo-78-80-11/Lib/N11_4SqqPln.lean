import IGBlueprint.Lib.N11_4TffGat
import IGBlueprint.Lib.N11_4SsnSee
import IGBlueprint.Lib.N10_8FinSep
import IGBlueprint.Lib.N7_3FinTrav
import IGBlueprint.Lib.N11_4SdgDefs
import IGBlueprint.Lib.N11_4ScwOrd

/-! # Node 11.4, the middle of a walk, `SealStep`: the pocket between a path and a wall (plane topology)

`Sit`: a lane with the chart `φ`, its wall `W` on the ray `t`, the other bank on `X`, a connected set `P` in it from the first end, which misses the other bank and the goal,
and the component `R` off all this which has the goal on its boundary. `meets_sub`: if a connected set off `W` and `P` meets `R`, then its parts in the lane lie in `R`.
`no_link`: a wall point between the end and a point of `P` is not on the boundary of `R`, unless it lies on `P`. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqq
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open IGBlueprint.Lib.N7_3Fin (realPt_mem)

structure Sit (t : Side) (φ : SphereMap) (V : Region) (W X P : Set Sph) (R : Region) : Prop where
  chart : Extended φ half V
  inj : InjOn φ (closure half)
  sub : V ⊆ half
  comp : IsComp (half \ (W ∪ X)) V
  own : ∀ r : ℝ, 0 ≤ t.sign * r → φ (realPt r) ∈ W
  opp : ∀ r : ℝ, t.sign * r < 0 → φ (realPt r) ∈ X
  closed : IsClosed P
  conn : IsPreconnected P
  img : P ⊆ φ '' closure half
  miss : ∀ r : ℝ, t.sign * r < 0 → φ (realPt r) ∉ P
  far : φ pole ∉ P
  zero : φ (pt 0) ∈ P
  region : IsComp (half \ (W ∪ X ∪ P)) R
  rsub : R ⊆ V
  goal : φ pole ∈ closure R

variable {t : Side} {φ : SphereMap} {V R : Region} {W X P : Set Sph}

/-- The path in the chart. -/
def hat (φ : SphereMap) (P : Set Sph) : Set Sph := closure half ∩ φ ⁻¹' P

theorem two_cases {p : Sph} (hp : p ∈ closure half) (hn : p ∉ half) : p = pole ∨ ∃ r : ℝ, p = realPt r := by
  rcases N7_3Fin.closed_cases hp with h | h | h
  · exact absurd h hn
  · exact Or.inl h
  · exact Or.inr h

theorem half_o : IsOpen half := OnePoint.isOpenMap_coe _ QuantumZipper.isOpen_H

theorem value_cont : ContinuousOn value {pole}ᶜ := by
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  induction p using OnePoint.rec with
  | infty => exact absurd rfl hp
  | coe z => exact (OnePoint.continuousAt_coe).2 continuousAt_id

theorem pole_cl {c : ℝ} (hc : c ≠ 0) : pole ∈ closure {p : Sph | ∃ r : ℝ, 0 < c * r ∧ p = realPt r} := by
  have h1 : Tendsto (fun n : ℕ => ((c * (n + 1) : ℝ) : ℂ)) atTop (coclosedCompact ℂ) := by
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have : (fun n : ℕ => ‖((c * (n + 1) : ℝ) : ℂ)‖) = fun n : ℕ => |c| * ((n : ℝ) + 1) := by
      funext n; rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ n + 1)]
    rw [this]
    exact (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop (abs_pos.2 hc)
  refine mem_closure_of_tendsto (OnePoint.tendsto_coe_infty.comp h1) (Eventually.of_forall fun n => ⟨c * (n + 1), ?_, rfl⟩)
  have : 0 < c * c := mul_self_pos.2 hc
  have h2 : (0:ℝ) < n + 1 := by positivity
  rw [← mul_assoc]; positivity

namespace Sit
variable (S : Sit t φ V W X P R)
include S

theorem cont : ContinuousOn φ (closure half) := S.chart.2

theorem image_half : φ '' half = V := S.chart.1.2.2.1.image_eq

theorem hat_closed : IsClosed (hat φ P) := S.cont.preimage_isClosed_of_isClosed isClosed_closure S.closed

/-- Limits in the picture are limits in the chart. -/
theorem cl_of {A : Set Sph} (hA : A ⊆ half) {p : Sph} (hp : p ∈ closure half) (h : φ p ∈ closure (φ '' A)) : p ∈ closure A := by
  have h1 : IsClosed (φ '' closure A) := (isClosed_closure.isCompact.image_of_continuousOn (S.cont.mono (closure_mono hA))).isClosed
  obtain ⟨q, hq, e⟩ := closure_minimal (image_mono subset_closure) h1 h
  rwa [← S.inj (closure_mono hA hq) hp e]

theorem cl_img {A : Set Sph} (hA : A ⊆ half) : closure (φ '' A) ⊆ φ '' closure A :=
  closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn (S.cont.mono (closure_mono hA))).isClosed

theorem hat_conn : IsPreconnected (hat φ P) := by
  let f : closure half → Sph := fun p => φ p
  have : CompactSpace (closure half) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  have hf : Continuous f := S.cont.restrict
  have hE := hf.isClosedEmbedding (fun a b e => Subtype.ext (S.inj a.2 b.2 e))
  have e1 : f '' (f ⁻¹' P) = P := image_preimage_eq_of_subset fun p hp => by obtain ⟨q, hq, e⟩ := S.img hp; exact ⟨⟨q, hq⟩, e⟩
  have h1 : IsPreconnected (f ⁻¹' P) := hE.isInducing.isPreconnected_image.1 (e1.symm ▸ S.conn)
  have e2 : hat φ P = Subtype.val '' (f ⁻¹' P) := by
    ext p; constructor
    · exact fun h => ⟨⟨p, h.1⟩, h.2, rfl⟩
    · rintro ⟨q, hq, rfl⟩; exact ⟨q.2, hq⟩
  rw [e2]; exact h1.image _ continuous_subtype_val.continuousOn

/-- The other bank with the goal. -/
def bk (_ : Sit t φ V W X P R) : Set Sph := insert pole {p | ∃ r : ℝ, t.sign * r < 0 ∧ p = realPt r}

theorem bk_conn : IsPreconnected S.bk := by
  have hc : t.sign ≠ 0 := by cases t <;> simp [Side.sign]
  have e : {p : Sph | ∃ r : ℝ, t.sign * r < 0 ∧ p = realPt r} = {p : Sph | ∃ r : ℝ, 0 < -t.sign * r ∧ p = realPt r} := by
    ext p; exact exists_congr fun r => and_congr_left fun _ => by rw [neg_mul]; exact neg_pos.symm
  have h1 : IsPreconnected {r : ℝ | t.sign * r < 0} := by
    have : Convex ℝ {r : ℝ | t.sign * r < 0} := convex_halfSpace_lt (IsLinearMap.mk (fun x y => mul_add _ x y) fun c x => by simp only [smul_eq_mul]; ring) 0
    exact this.isPreconnected
  have h2 : IsPreconnected {p : Sph | ∃ r : ℝ, t.sign * r < 0 ∧ p = realPt r} := by
    have h3 := h1.image realPt (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn
    convert h3 using 1
    ext p; exact exists_congr fun r => and_congr_right fun _ => eq_comm
  refine h2.subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
  rw [e]; exact pole_cl (neg_ne_zero.2 hc)

theorem bk_sub {p : Sph} (hp : p ∈ S.bk) : p ∈ closure half ∧ p ∉ hat φ P := by
  rcases hp with rfl | ⟨r, hr, rfl⟩
  · exact ⟨N17_2Chart.pole_mem, fun h => S.far h.2⟩
  · exact ⟨realPt_mem r, fun h => S.miss r hr h.2⟩

/-- A component off the path which comes to the other bank comes to the goal, with all points near it. -/
theorem to_goal {q b : Sph} (hb : b ∈ S.bk) (h : b ∈ closure (connectedComponentIn (half \ hat φ P) q)) :
    connectedComponentIn (half \ hat φ P) q ∈ 𝓝[half] pole := by
  set C := connectedComponentIn (half \ hat φ P) q with hC
  let u : Set Sph := interior (C ∪ halfᶜ)
  let v : Set Sph := interior (Cᶜ ∪ halfᶜ)
  have hu : ∀ p ∈ S.bk, p ∈ closure C → p ∈ u := fun p hp hc => by
    have h1 := N11_4Tff.comp_nhds S.hat_closed hc (S.bk_sub hp).2
    rw [mem_interior_iff_mem_nhds]
    obtain ⟨O, hO, hO'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
    exact mem_of_superset hO fun y hy => by
      by_cases hy' : y ∈ half
      · exact Or.inl (hO' ⟨hy, hy'⟩)
      · exact Or.inr hy'
  have hv : ∀ p, p ∉ closure C → p ∈ v := fun p hp => by
    rw [mem_interior_iff_mem_nhds]
    exact mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hp) fun y hy => Or.inl fun h => hy (subset_closure h)
  have hpole : pole ∈ S.bk := Or.inl rfl
  have hin : pole ∈ u := by
    by_contra hn
    obtain ⟨p, hp, hpu, hpv⟩ := S.bk_conn u v isOpen_interior isOpen_interior
      (fun p hp => (em (p ∈ closure C)).imp (hu p hp) (hv p)) ⟨b, hb, hu b hb h⟩ ⟨pole, hpole, hv _ fun k => hn (hu _ hpole k)⟩
    obtain ⟨y, hy, hyh⟩ := mem_closure_iff.1 (S.bk_sub hp).1 (u ∩ v) (isOpen_interior.inter isOpen_interior) ⟨hpu, hpv⟩
    rcases interior_subset hy.1 with h1 | h1
    · rcases interior_subset hy.2 with h2 | h2
      · exact h2 h1
      · exact h2 hyh
    · exact h1 hyh
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨_, mem_interior_iff_mem_nhds.1 hin, ?_⟩
  rintro y ⟨h1 | h1, h2⟩
  · exact h1
  · exact absurd h2 h1

/-- **A connected set off the wall and the path which meets the domain** has its parts in the lane in the domain. -/
theorem meets_sub {E Q : Set Sph} (hE : IsPreconnected E) (hs : E ⊆ half \ (W ∪ P)) (hm : (E ∩ R).Nonempty) (hQ : IsPreconnected Q) (hQE : Q ⊆ E)
    (hQV : Q ⊆ V) : Q ⊆ R := by
  rcases Q.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · exact empty_subset _
  have hVK : V ⊆ half \ (W ∪ X) := N11_4Ssn.comp_sub S.comp
  obtain ⟨q', hq', rfl⟩ : q ∈ φ '' half := S.image_half.symm ▸ hQV hq
  have hbase : q' ∈ half \ hat φ P := ⟨hq', fun h => (hs (hQE hq)).2 (Or.inr h.2)⟩
  set C := connectedComponentIn (half \ hat φ P) q' with hC
  have hqC : q' ∈ C := mem_connectedComponentIn hbase
  have hCs : C ⊆ half \ hat φ P := connectedComponentIn_subset _ _
  have hCh : C ⊆ half := fun p hp => (hCs hp).1
  have hCo : IsOpen C := by
    have : LocallyConnectedSpace Sph := inferInstance
    exact (half_o.sdiff S.hat_closed).connectedComponentIn
  have hO : IsOpen (φ '' C) := isOpen_image_uniform S.chart S.sub hCh hCo
  have hCi : φ '' C ⊆ half \ (W ∪ X ∪ P) := by
    rintro _ ⟨p, hp, rfl⟩
    have h1 := hVK (S.image_half ▸ mem_image_of_mem φ (hCh hp))
    exact ⟨h1.1, fun h => h.elim h1.2 fun h => (hCs hp).2 ⟨subset_closure (hCh hp), h⟩⟩
  have main : (φ '' C ∩ R).Nonempty := by
    by_cases hb : ∃ b ∈ S.bk, b ∈ closure C
    · obtain ⟨b, hb, hbC⟩ := hb
      have h1 := S.to_goal hb hbC
      have h2 : pole ∈ closure (half ∩ φ ⁻¹' R) := by
        refine S.cl_of inter_subset_left N17_2Chart.pole_mem ?_
        have : φ '' (half ∩ φ ⁻¹' R) = R := by
          rw [image_inter_preimage, S.image_half]; exact inter_eq_right.2 S.rsub
        rw [this]; exact S.goal
      obtain ⟨O, hO, hO'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
      obtain ⟨r, hr, hr'⟩ := mem_closure_iff_nhds.1 h2 O hO
      exact ⟨φ r, mem_image_of_mem φ (hO' ⟨hr, hr'.1⟩), hr'.2⟩
    · push Not at hb
      have h1 : E ⊆ φ '' C := by
        refine hE.subset_of_closure_inter_subset hO ⟨_, hQE hq, mem_image_of_mem φ hqC⟩ ?_
        rintro e ⟨he, heE⟩
        obtain ⟨p, hp, rfl⟩ := S.cl_img hCh he
        have hpc := closure_mono hCh hp
        by_cases hph : p ∈ half
        · have hpn : p ∉ hat φ P := fun h => (hs heE).2 (Or.inr h.2)
          refine mem_image_of_mem φ (N11_4Tff.comp_closed (half_o.sdiff S.hat_closed) hp ⟨hph, hpn⟩)
        · rcases two_cases hpc hph with rfl | ⟨r, rfl⟩
          · exact absurd hp (hb _ (Or.inl rfl))
          · rcases lt_or_ge (t.sign * r) 0 with h | h
            · exact absurd hp (hb _ (Or.inr ⟨r, h, rfl⟩))
            · exact absurd (Or.inl (S.own r h)) (hs heE).2
      obtain ⟨e, he, heR⟩ := hm
      exact ⟨e, h1 he, heR⟩
  have h2 : φ '' C ⊆ R := N11_4Ssn.comp_max S.region (isPreconnected_connectedComponentIn.image φ (S.cont.mono fun p hp => subset_closure (hCh hp))) hCi main
  exact N11_4Ssn.comp_max S.region hQ (fun p hp => ⟨(hVK (hQV hp)).1, fun h => h.elim (hVK (hQV hp)).2 fun h => (hs (hQE hp)).2 (Or.inr h)⟩)
    ⟨_, hq, h2 (mem_image_of_mem φ hqC)⟩

/-- **A wall point below the path is not on the boundary of the domain.** -/
theorem no_link {r l : ℝ} (hr : 0 < t.sign * r) (hrl : t.sign * r < t.sign * l) (hl : φ (realPt l) ∈ P) (hp : φ (realPt r) ∉ P) : φ (realPt r) ∉ closure R := by
  intro hc
  let A : Set Sph := half ∩ φ ⁻¹' R
  have eA : φ '' A = R := by rw [image_inter_preimage, S.image_half]; exact inter_eq_right.2 S.rsub
  have h1 : realPt r ∈ closure A := S.cl_of inter_subset_left (realPt_mem r) (by rw [eA]; exact hc)
  have h2 : pole ∈ closure A := S.cl_of inter_subset_left N17_2Chart.pole_mem (by rw [eA]; exact S.goal)
  have cA : IsPreconnected A := by
    let f : closure half → Sph := fun p => φ p
    have : CompactSpace (closure half) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
    have hE := (S.cont.restrict : Continuous f).isClosedEmbedding (fun a b e => Subtype.ext (S.inj a.2 b.2 e))
    have e1 : f '' (Subtype.val ⁻¹' A) = R := by
      rw [← eA]; ext p; constructor
      · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, rfl⟩
      · rintro ⟨q, hq, rfl⟩; exact ⟨⟨q, subset_closure hq.1⟩, hq, rfl⟩
    have h1 := hE.isInducing.isPreconnected_image.1 (e1.symm ▸ N11_4Ssn.comp_conn S.region)
    have := h1.image _ continuous_subtype_val.continuousOn
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 (fun p hp => subset_closure hp.1)] at this
  have hAP : ∀ p ∈ A, φ p ∉ P := fun p hp h => (N11_4Ssn.comp_sub S.region hp.2).2 (Or.inr h)
  -- in the plane, with the wall point at the origin
  let v : Sph → ℂ := fun p => value p - r
  have hv : ContinuousOn v {pole}ᶜ := value_cont.sub continuousOn_const
  have vi : ∀ {p q : Sph}, p ≠ pole → q ≠ pole → v p = v q → p = q := fun {p q} h h' e => by
    rw [← N17_2Chart.pt_value h, ← N17_2Chart.pt_value h', sub_left_injective e]
  have vr : ∀ x : ℝ, v (realPt x) = ((x - r : ℝ) : ℂ) := fun x => by rw [Complex.ofReal_sub]; rfl
  have vim : ∀ p ∈ closure half, p ≠ pole → 0 ≤ (v p).im := fun p hp hn => by
    have e : (v p).im = (value p).im := by show (value p - r).im = _; rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
    rw [e]
    rcases N7_3Fin.closed_cases hp with ⟨w, hw, rfl⟩ | h | ⟨x, rfl⟩
    · exact le_of_lt hw
    · exact absurd h hn
    · exact (Complex.ofReal_im x).ge
  have fP : ∀ p ∈ hat φ P, p ≠ pole := fun p hp e => S.far (e ▸ hp.2)
  have fA : ∀ p ∈ A, p ≠ pole := fun p hp e => N11_4Tfr.half_fin hp.1 e
  have cJ : IsCompact (v '' hat φ P) := S.hat_closed.isCompact.image_of_continuousOn (hv.mono fP)
  have cK : IsPreconnected (insert 0 (v '' A)) := by
    refine (cA.image v (hv.mono fA)).subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
    have h3 : v (realPt r) = 0 := by rw [vr, sub_self, Complex.ofReal_zero]
    rw [← h3]
    exact ((hv _ (OnePoint.coe_ne_infty _)).mono fA).mem_closure_image h1
  obtain ⟨M, hM⟩ := cJ.isBounded.exists_norm_le
  obtain ⟨b, hb, hbM⟩ : ∃ b ∈ A, M < ‖v b‖ := by
    by_contra hn
    push Not at hn
    refine N11_4Scw.not_bdd (inter_subset_left : A ⊆ half) h2 (isBounded_iff_forall_norm_le.2 ⟨M + ‖(r : ℂ)‖, ?_⟩)
    rintro _ ⟨p, hp, rfl⟩
    have : value p = v p + r := (sub_add_cancel _ _).symm
    rw [this]
    exact (norm_add_le _ _).trans (by gcongr; exact hn p hp)
  have m0 : ((0 - r : ℝ) : ℂ) ∈ v '' hat φ P := ⟨realPt 0, ⟨realPt_mem 0, by rw [mem_preimage, N7_3Fin.realPt_zero]; exact S.zero⟩, vr 0⟩
  have ml : ((l - r : ℝ) : ℂ) ∈ v '' hat φ P := ⟨realPt l, ⟨realPt_mem l, hl⟩, vr l⟩
  have key : (insert 0 (v '' A) ∩ v '' hat φ P).Nonempty := by
    have go : ∀ {x y : ℝ}, x < 0 → 0 < y → (x : ℂ) ∈ v '' hat φ P → (y : ℂ) ∈ v '' hat φ P → (insert 0 (v '' A) ∩ v '' hat φ P).Nonempty := fun {x y} hx hy h h' =>
      N10_8Fin.cross_far cJ (S.hat_conn.image v (hv.mono fP)) (by rintro _ ⟨p, hp, rfl⟩; exact vim p hp.1 (fP p hp)) hx hy h h' cK
        (by rintro _ (rfl | ⟨p, hp, rfl⟩); exacts [le_rfl, vim p (subset_closure hp.1) (fA p hp)]) (mem_insert _ _) (mem_insert_of_mem _ (mem_image_of_mem v hb))
        fun z hz => (hM z hz).trans_lt hbM
    cases t
    · simp only [Side.sign] at hr hrl
      exact go (by linarith) (by linarith) ml m0
    · simp only [Side.sign] at hr hrl
      exact go (by linarith) (by linarith) m0 ml
  obtain ⟨z, rfl | ⟨p, hpA, rfl⟩, q, hq, e⟩ := key
  · have : q = realPt r := vi (fP q hq) (OnePoint.coe_ne_infty _) (by rw [e, vr, sub_self, Complex.ofReal_zero])
    exact hp (this ▸ hq.2)
  · exact hAP p hpA (vi (fP q hq) (fA p hpA) e ▸ hq.2)

end Sit

end IGBlueprint.Lib.N11_4Sqq
