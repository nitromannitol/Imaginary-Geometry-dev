import IGBlueprint.Lib.N13_2FinInc
import IGBlueprint.Lib.N7_3FinLast
import IGBlueprint.Lib.N3_2FullBranch
import IGBlueprint.Lib.N15_8FinRegion
import IGBlueprint.Lib.N6_4FinSpec

/-!
# Node 13.2: the regions beyond a walk, in the two charts

`Rgn s f K`: the chart `f` opens a component of the half-plane off `K`, which keeps the side opposite to
`s`. `lift_region`: an inclusion `E` with `E '' K' = K` lifts to an inclusion between the charts of the
two regions.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N13_2Fin

open IGBlueprint IGBlueprint.Lib.N6_4Fin
open IGBlueprint.Lib.N8_1Fin (reO reO_apply)
open IGBlueprint.Lib.N7_3Fin (Emb Trav Walk Side1 sign_opp sign_sq sign_ne shut shut_eq mem_opp realPt_not_half
  closed_cases realPt_zero)

/-- The chart `f` opens a component of the half-plane off `K`. -/
structure Rgn (s : Side) (f : SphereMap) (K : Set Sph) : Prop where
  emb : Emb f
  miss : ∀ p ∈ half, f p ∉ K
  bd : ∀ x : ℝ, f (realPt x) ∈ half → f (realPt x) ∈ K
  opp : ∀ y : ℝ, 0 < s.opp.sign * y → ∃ z, 0 < s.opp.sign * z ∧ f (realPt z) = realPt y
  clsd : IsClosed K
  off : ∀ y : ℝ, 0 < s.opp.sign * y → realPt y ∉ K

variable {s : Side}

theorem half_not_shut {p : Sph} (hp : p ∈ half) : p ∉ shut s := by
  rintro ⟨x, -, rfl⟩
  exact realPt_not_half x hp

theorem rgn_trav {f : SphereMap} {P : Curve} (h : Trav s f P) : Rgn s f P.trace where
  emb := h.emb
  miss := fun p hp hm => half_not_shut hp (h.of_trace (subset_closure hp) hm)
  bd := fun x hx => by
    rcases le_total (s.sign * x) 0 with h1 | h1
    · have h2 : f (realPt x) ∈ s.opp.physicalRay ∪ P.trace := by
        rw [← h.left]; exact ⟨_, ⟨x, h1, rfl⟩, rfl⟩
      rcases h2 with ⟨y, -, hy⟩ | h2
      · rw [← hy] at hx
        exact (realPt_not_half y hx).elim
      · exact h2
    · obtain ⟨g, hg, -⟩ := h.real
      rw [hg x h1] at hx
      exact (realPt_not_half _ hx).elim
  opp := fun y hy => by
    have h1 : realPt y ∈ f '' shut s := by rw [h.left]; exact Or.inl ⟨y, hy, rfl⟩
    obtain ⟨p, hp, e⟩ := h1
    have h2 := h.of_opp (N7_3Fin.shut_sub s hp) (by rw [e]; exact ⟨y, hy, rfl⟩)
    obtain ⟨z, hz, rfl⟩ := h2
    exact ⟨z, hz, e⟩
  clsd := N9_8.isClosed_trace P
  off := fun y hy hm => disjoint_left.1 h.walk.off hm ⟨y, hy, rfl⟩

theorem rgn_side {A : Curve} {r : Pocket} (h : Side1 s A r) : Rgn s r.chart A.trace where
  emb := h.emb
  miss := h.last.disj
  bd := fun x hx => by
    rcases le_total (s.sign * x) 0 with h1 | h1
    · have h2 : r.chart (realPt x) ∈ shut s := by
        rw [← h.shut_image]; exact ⟨_, ⟨x, h1, rfl⟩, rfl⟩
      exact (half_not_shut hx h2).elim
    · exact h.right h1
  opp := fun y hy => by
    have h1 := h.base
    rw [Pocket.base, bank, h.side] at h1
    have h2 : realPt y ∈ s.opp.physicalRay := ⟨y, hy, rfl⟩
    rw [← h1] at h2
    obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := h2
    exact ⟨z, hz, e⟩
  clsd := N9_8.isClosed_trace A
  off := fun y hy hm => disjoint_left.1 h.walk.off hm ⟨y, hy, rfl⟩

section Lift

variable {E f f' : SphereMap} {T : ℝ ≃o ℝ} {a b : ℝ} {K K' : Set Sph}

theorem inv_spec {f : SphereMap} (hf : Emb f) {y : Sph} (hy : y ∈ f '' closure half) :
    InverseOn f (closure half) y ∈ closure half ∧ f (InverseOn f (closure half) y) = y := by
  obtain ⟨x, hx, rfl⟩ := hy
  rw [inverseOn_eq hf.inj hx]
  exact ⟨hx, rfl⟩

theorem image_closed {f : SphereMap} (hf : Emb f) : IsClosed (f '' closure half) :=
  (isClosed_closure.isCompact.image_of_continuousOn hf.cont).isClosed

theorem emb_open {f : SphereMap} (hf : Emb f) : IsOpen (f '' half) := by
  rw [hf.pre.image_half]
  exact OnePoint.isOpenMap_coe _ (N3_2.open_upper_image hf.diff hf.injH)

theorem side_T (hE : Inc s E T a b) (σ : Side) {y : ℝ} : 0 < σ.sign * T y ↔ 0 < σ.sign * y := by
  have := N8_1Fin.ray_mv hE.zero σ y
  exact this

/-- The image of one region lies in the other region. -/
theorem region_sub (hE : Inc s E T a b) (h' : Rgn s f' K') (h : Rgn s f K)
    (hK : ∀ p ∈ closure half, E p ∈ K → p ∈ K') : MapsTo (E ∘ f') half (f '' half) := by
  have hEm := hE.emb
  set V := (E ∘ f') '' half with hV
  have hg : Emb (E ∘ f') := hEm.comp h'.emb
  have hcon : IsPreconnected V := half_conn.image _ (hg.cont.mono subset_closure)
  have hVs : V ⊆ half \ K := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨hg.up hp, fun hm => h'.miss p hp (hK _ (h'.emb.maps (subset_closure hp)) hm)⟩
  have hDs : f '' half ⊆ half := by
    rintro _ ⟨p, hp, rfl⟩
    exact h.emb.up hp
  have hDc : closure (f '' half) ∩ (half \ K) ⊆ f '' half := by
    rintro z ⟨hz, hzh, hzK⟩
    obtain ⟨p, hp, rfl⟩ := closure_minimal (image_mono subset_closure) (image_closed h.emb) hz
    rcases closed_cases hp with h1 | rfl | ⟨x, rfl⟩
    · exact ⟨p, h1, rfl⟩
    · rw [h.emb.inf] at hzh
      obtain ⟨w, -, hw⟩ := hzh
      exact (pt_ne_pole w hw).elim
    · exact (hzK (h.bd x hzh)).elim
  -- a common point
  set y₀ : ℝ := s.opp.sign * (a / 2) with hy₀
  have ha := hE.incl.apos
  have e0 : s.opp.sign * y₀ = a / 2 := by rw [hy₀, ← mul_assoc, sign_sq, one_mul]
  have h1 : 0 < s.opp.sign * y₀ := by rw [e0]; linarith
  have h2 : y₀ ∉ Gap s a b := fun h => by
    have := h.1
    rw [e0] at this
    linarith
  obtain ⟨z', -, hz'⟩ := h'.opp y₀ h1
  have h3 := hE.real y₀ h2
  have h4 : 0 < s.opp.sign * T y₀ := (side_T hE _).2 h1
  obtain ⟨z, -, hz⟩ := h.opp _ h4
  have h5 : realPt (T y₀) ∈ closure (f '' half) := by
    rw [← hz]
    exact ((h.emb.cont _ (realPt_mem z)).mono subset_closure).mem_closure_image (realPt_mem z)
  obtain ⟨U, hU, hyU, hUD⟩ := N15_8Fin.half_near h.clsd (emb_open h.emb) hDc (h.off _ h4) h5 hDs
  have h6 : realPt (T y₀) ∈ closure V := by
    rw [← h3, ← hz']
    exact ((hg.cont _ (realPt_mem z')).mono subset_closure).mem_closure_image (realPt_mem z')
  obtain ⟨p, hpU, hpV⟩ := mem_closure_iff.1 h6 U hU hyU
  have h7 := hcon.subset_of_closure_inter_subset (emb_open h.emb)
    ⟨p, hpV, hUD ⟨hpU, (hVs hpV).1⟩⟩ ((inter_subset_inter_right _ hVs).trans hDc)
  exact fun q hq => h7 ⟨q, hq, rfl⟩

/-- The missing interval in the chart of the region. -/
theorem gap_pull (ha : 0 < a) (hab : a < b) (h' : Rgn s f' K') : ∃ a₁ b₁, 0 < a₁ ∧ a₁ < b₁ ∧
    ∀ y, y ∈ Gap s a₁ b₁ ↔ f' (realPt y) ∈ realPt '' Gap s a b := by
  set o := s.opp.sign with ho
  have hoo : ∀ x : ℝ, o * (o * x) = x := fun x => by rw [← mul_assoc, sign_sq, one_mul]
  obtain ⟨φ, hφe⟩ : ∃ φ : ℝ → ℝ, ∀ t, φ t =
    o * (value (InverseOn f' (closure half) (realPt (o * t)))).re := ⟨_, fun _ => rfl⟩
  have key : ∀ t, 0 < t → 0 < φ t ∧ f' (realPt (o * φ t)) = realPt (o * t) := by
    intro t ht
    obtain ⟨z, hz, e⟩ := h'.opp (o * t) (by show 0 < o * (o * t); rwa [hoo])
    have h1 : φ t = o * z := by
      rw [hφe, ← e, inverseOn_eq h'.emb.inj (realPt_mem z)]
      rfl
    rw [h1, hoo]
    exact ⟨hz, e⟩
  have hφ : ContinuousOn φ (Icc a b) := by
    have h1 : ContinuousOn (InverseOn f' (closure half)) (f' '' closure half) :=
      N14_1.continuousOn_inverseOn isClosed_closure.isCompact h'.emb.cont h'.emb.inj
    have h2 : Continuous fun t : ℝ => realPt (o * t) :=
      (OnePoint.continuous_coe.comp Complex.continuous_ofReal).comp (continuous_const.mul continuous_id)
    have h3 : MapsTo (fun t : ℝ => realPt (o * t)) (Icc a b) (f' '' closure half) := fun t ht => by
      obtain ⟨-, e⟩ := key t (ha.trans_le ht.1)
      exact ⟨_, realPt_mem _, e⟩
    have h4 := h1.comp h2.continuousOn h3
    refine ContinuousOn.congr ?_ fun t _ => hφe t
    intro t ht
    have h5 : InverseOn f' (closure half) (realPt (o * t)) ≠ pole := by
      obtain ⟨-, e⟩ := key t (ha.trans_le ht.1)
      rw [← e, inverseOn_eq h'.emb.inj (realPt_mem _)]
      exact pt_ne_pole _
    exact continuousWithinAt_const.mul ((Complex.continuous_re.tendsto _).comp
      ((N4_5.continuousAt_value h5).tendsto.comp (h4 t ht)))
  have him := hφ.image_Icc hab.le
  set a₁ := sInf (φ '' Icc a b)
  set b₁ := sSup (φ '' Icc a b)
  have hm : ∀ {t}, t ∈ Icc a b → φ t ∈ Icc a₁ b₁ := fun {t} ht => him ▸ ⟨t, ht, rfl⟩
  have hle : a₁ ≤ b₁ := (hm (left_mem_Icc.2 hab.le)).1.trans (hm (left_mem_Icc.2 hab.le)).2
  refine ⟨a₁, b₁, ?_, ?_, fun y => ?_⟩
  · have h1 : a₁ ∈ φ '' Icc a b := him ▸ left_mem_Icc.2 hle
    obtain ⟨t, ht, e⟩ := h1
    rw [← e]
    exact (key t (ha.trans_le ht.1)).1
  · refine lt_of_le_of_ne hle fun e => hab.ne ?_
    have h1 := hm (left_mem_Icc.2 hab.le)
    have h2 := hm (right_mem_Icc.2 hab.le)
    rw [e, Icc_self, mem_singleton_iff] at h1 h2
    have h3 := (key a ha).2.symm.trans ((by rw [h1, h2] : f' (realPt (o * φ a)) =
      f' (realPt (o * φ b))).trans (key b (ha.trans hab)).2)
    exact mul_left_cancel₀ (sign_ne _) (realPt_inj h3)
  · show o * y ∈ Icc a₁ b₁ ↔ _
    rw [← him]
    constructor
    · rintro ⟨t, ht, e⟩
      have h1 := (key t (ha.trans_le ht.1)).2
      rw [e, hoo] at h1
      exact ⟨o * t, by show o * (o * t) ∈ Icc a b; rwa [hoo], h1.symm⟩
    · rintro ⟨x, hx, e⟩
      have hx' : o * x ∈ Icc a b := hx
      refine ⟨o * x, hx', ?_⟩
      have h1 := (key (o * x) (ha.trans_le hx'.1)).2
      rw [hoo, e] at h1
      rw [← realPt_inj (h'.emb.inj (realPt_mem _) (realPt_mem _) h1), hoo]

/-- **Lifting an inclusion to the charts of two regions.** -/
theorem lift_region (hE : Inc s E T a b) (h' : Rgn s f' K') (h : Rgn s f K)
    (hK : ∀ p ∈ closure half, E p ∈ K → p ∈ K') (hK' : ∀ p ∈ K', E p ∈ K)
    (h0 : E (f' (pt 0)) = f (pt 0)) :
    ∃ (F : SphereMap) (T₁ : ℝ ≃o ℝ) (a₁ b₁ : ℝ), Inc s F T₁ a₁ b₁ ∧
      (∀ z ∈ closure half, E (f' z) = f (F z)) ∧
      ∀ y, y ∈ Gap s a₁ b₁ ↔ f' (realPt y) ∈ realPt '' Gap s a b := by
  have hg : Emb (E ∘ f') := hE.emb.comp h'.emb
  have hsub := region_sub hE h' h hK
  have hcl : MapsTo (E ∘ f') (closure half) (f '' closure half) := fun z hz => by
    have h1 := ((hg.cont z hz).mono subset_closure).mem_closure_image hz
    refine closure_minimal ?_ (image_closed h.emb) h1
    rintro _ ⟨p, hp, rfl⟩
    exact image_mono subset_closure (hsub hp)
  set Inv := InverseOn f (closure half) with hInv
  set F : SphereMap := Inv ∘ (E ∘ f') with hF
  have hs : ∀ z ∈ closure half, F z ∈ closure half ∧ f (F z) = E (f' z) := fun z hz =>
    inv_spec h.emb (hcl hz)
  have hup : MapsTo F half half := fun z hz => by
    obtain ⟨p, hp, e⟩ := hsub hz
    show Inv ((E ∘ f') z) ∈ half
    rw [← e, hInv, inverseOn_eq h.emb.inj (subset_closure hp)]
    exact hp
  have hFe : Emb F := by
    refine ⟨?_, ?_, ?_, hup, ?_⟩
    · exact (N14_1.continuousOn_inverseOn isClosed_closure.isCompact h.emb.cont h.emb.inj).comp hg.cont hcl
    · intro x hx y hy e
      refine hg.inj hx hy ?_
      show E (f' x) = E (f' y)
      rw [← (hs x hx).2, ← (hs y hy).2, e]
    · refine h.emb.inj (hs _ pole_mem).1 pole_mem ?_
      rw [(hs _ pole_mem).2, h.emb.inf]
      exact hg.inf
    · have hc := h.emb.pre.conf
      have hi := InteractingSLE.isConformalBijection_invFunOn QuantumZipper.isOpen_H hc
      have hmg : MapsTo (localCoord (E ∘ f')) H (localCoord f '' H) := by
        intro z hz
        have h1 := hsub (show pt z ∈ half from ⟨z, hz, rfl⟩)
        rw [hg.pt_eq hz, h.emb.pre.image_half] at h1
        obtain ⟨w, hw, e⟩ := h1
        rwa [← OnePoint.coe_injective e]
      refine (hi.1.comp hg.diff hmg).congr fun z hz => ?_
      have h2 := Function.invFunOn_mem (hmg hz)
      have h3 := Function.invFunOn_eq (hmg hz)
      show value (Inv ((E ∘ f') (pt z))) = _
      rw [hg.pt_eq hz, ← h3, ← h.emb.pt_eq h2, hInv,
        inverseOn_eq h.emb.inj (subset_closure ⟨_, h2, rfl⟩)]
      rfl
  obtain ⟨a₁, b₁, ha₁, hab₁, hgap⟩ := gap_pull hE.incl.apos hE.incl.ab h'
  have hreal : ∀ y ∉ Gap s a₁ b₁, ∃ y', F (realPt y) = realPt y' := by
    intro y hy
    rw [hgap] at hy
    obtain ⟨h1, h2⟩ := hs _ (realPt_mem y)
    rcases closed_cases h1 with h3 | h3 | ⟨x, hx⟩
    · exfalso
      have h4 : E (f' (realPt y)) ∈ half := h2 ▸ h.emb.up h3
      have h5 : E (f' (realPt y)) ∉ K := h2 ▸ h.miss _ h3
      rcases closed_cases (h'.emb.maps (realPt_mem y)) with h6 | h6 | ⟨x, hx⟩
      · exact h5 (hK' _ (h'.bd y h6))
      · exact pt_ne_pole _ (h'.emb.inj (realPt_mem y) pole_mem (h6.trans h'.emb.inf.symm))
      · rw [hx] at hy h4
        rw [hE.real x fun h => hy ⟨x, h, rfl⟩] at h4
        exact realPt_not_half _ h4
    · exact (pt_ne_pole _ (hFe.inj (realPt_mem y) pole_mem (h3.trans hFe.inf.symm))).elim
    · exact ⟨x, hx⟩
  obtain ⟨j, hj, hjm⟩ := hE.miss
  obtain ⟨j₁, -, hj₁⟩ := h.opp j hj
  obtain ⟨T₁, hT₁⟩ := Inc.of_emb (s := s) hFe ha₁ hab₁
    (h.emb.inj (hs _ N17_2Chart.pt_zero_mem).1 N17_2Chart.pt_zero_mem
      ((hs _ N17_2Chart.pt_zero_mem).2.trans h0)) hreal ⟨j₁, by
        rintro ⟨x, hx, e⟩
        refine hjm ⟨f' x, h'.emb.maps hx, ?_⟩
        rw [← (hs x hx).2, e, hj₁]⟩
  exact ⟨F, T₁, a₁, b₁, hT₁, fun z hz => (hs z hz).2.symm, hgap⟩

end Lift

end IGBlueprint.Lib.N13_2Fin
