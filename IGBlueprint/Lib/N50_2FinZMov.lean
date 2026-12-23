import IGBlueprint.Lib.N50_2FinZNea
import IGBlueprint.Lib.N36_2FinWidSht

/-!
# Node 50.2, step `LastStep`: a lens in the logarithmic plane about a close point

`mv l a`: the lens `l` moved by the map `lam a` between the logarithmic planes about two points with the difference `a`. `valid_mv`: it is valid.
`chartAt_mv`: it has the same chart in the plane. `incident_mv`: it is incident to two lines which are linked with the two walls of `l`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
open IGBlueprint.Lib.N36_2Fin (H_sub)

variable {l : Lens} {a : ℂ}

/-- The lens in the other logarithmic plane. -/
def mv (l : Lens) (a : ℂ) : Lens := ⟨win (lam a '' points l.dom), fun s => packed (lam a (unpack (l.chart s))),
  fun z w => l.turn z w + ((lam a (l.liftMap w) - lam a (l.liftMap z)) / (l.liftMap w - l.liftMap z)).arg⟩

/-- The lens is bounded and far from the other point. -/
structure Frr (l : Lens) (a : ℂ) : Prop where
  valid : l.valid
  ok : LiftOK l
  cpt : IsCompact (closure (points l.dom))
  far : closure (points l.dom) ⊆ Far a

theorem Frr.room (h : Frr l a) : closure l.room = packed '' closure (points l.dom) := by
  have hc : Continuous packed := OnePoint.continuous_coe.comp continuous_pk
  exact (closure_minimal (image_mono subset_closure) (h.cpt.image hc).isClosed).antisymm (image_closure_subset_closure_image hc)

theorem Frr.pt_of (h : Frr l a) {x : Sph} (hx : x ∈ closure half) : ∃ w ∈ closure (points l.dom), l.chart x = packed w ∧ unpack (l.chart x) = w := by
  have h1 := h.valid.2.2.2.1.mapsTo hx
  rw [h.room] at h1
  obtain ⟨w, hw, e⟩ := h1
  exact ⟨w, hw, e.symm, by rw [← e]; exact unpack_pk w⟩

theorem open_lam {D : Set ℂ} (hD : IsOpen D) (hF : D ⊆ Far a) : IsOpen (lam a '' D) :=
  QuantumZipper.CA.isOpen_image_of_injOn (isOpen_far a) (fun _ h => (hasDerivAt_lam h).differentiableAt.differentiableWithinAt) (lam_inj a) hD hF

theorem Frr.dom (h : Frr l a) : points (mv l a).dom = lam a '' points l.dom :=
  (open_lam l.dom.isOpen (subset_closure.trans h.far)).interior_eq

theorem lift_mv (z : ℂ) : (mv l a).liftMap z = lam a (l.liftMap z) := unpack_pk _

theorem Frr.lift_mem (h : Frr l a) {z : ℂ} (hz : z ∈ closure H) : l.liftMap z ∈ closure (points l.dom) := by
  obtain ⟨w, hw, -, e⟩ := h.pt_of (N4_5.pt_mem_closure_half (N29_7Fin.mem_clH.1 hz))
  show unpack (l.chart (pt z)) ∈ _
  rw [e]; exact hw

/-- **The moved lens is valid.** -/
theorem Frr.valid_mv (h : Frr l a) : (mv l a).valid := by
  obtain ⟨⟨hH, hU, hbij, hcont, hdiff⟩, h2, h3, h4, h5⟩ := h.valid
  have hD : points l.dom ⊆ Far a := subset_closure.trans h.far
  have hc : Continuous packed := OnePoint.continuous_coe.comp continuous_pk
  have hon : onSphere (mv l a).dom = pt '' (lam a '' points l.dom) := by show pt '' points _ = _; rw [h.dom]
  have hpr : ∀ {x : Sph}, x ∈ closure half → (pt ∘ unpack ∘ (mv l a).chart) x = pt (lam a (unpack (l.chart x))) := fun {x} _ =>
    congrArg pt (unpack_pk _)
  have hin : ∀ {x : Sph}, x ∈ half → unpack (l.chart x) ∈ points l.dom := fun {x} hx => by
    obtain ⟨w, hw, e⟩ := h2 hx
    rw [← e, show unpack (packed w) = w from unpack_pk w]; exact hw
  have hun : ContinuousOn (unpack ∘ l.chart) (closure half) := by
    have h6 : ∀ x ∈ closure half, unpack (l.chart x) = unpk (value (l.chart x)) := fun x hx => by
      obtain ⟨w, -, e1, e2⟩ := h.pt_of hx
      rw [e2, e1]; exact (unpk_pk w).symm
    refine ContinuousOn.congr (f := fun x => unpk (value (l.chart x))) (continuousOn_unpk.comp (fun x hx => ?_) fun x hx => ?_) h6
    · obtain ⟨w, -, e1, -⟩ := h.pt_of hx
      exact ContinuousAt.comp_continuousWithinAt (by rw [e1]; exact N1_1.continuousAt_value _) (h3 x hx)
    · obtain ⟨w, -, e1, -⟩ := h.pt_of hx
      rw [e1]; exact pk_mem w
  have hlc : ContinuousOn (fun x => lam a (unpack (l.chart x))) (closure half) := (lam_cont a).comp hun fun x hx => by
    obtain ⟨w, hw, -, e⟩ := h.pt_of hx
    show unpack (l.chart x) ∈ _
    rw [e]; exact h.far hw
  refine ⟨⟨hH, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_, hc.comp_continuousOn hlc, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hon]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (open_lam l.dom.isOpen hD)
  · rw [hon, image_image]
    have h6 : IsConnected (points l.dom) := by
      have : IsConnected (pt '' points l.dom) := hU.2
      exact ⟨this.1.of_image, OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image.1 this.2⟩
    exact h6.image _ (OnePoint.continuous_coe.comp_continuousOn ((lam_cont a).mono hD))
  · intro x hx
    rw [hpr (subset_closure hx), hon]
    exact mem_image_of_mem _ (mem_image_of_mem _ (hin hx))
  · intro x hx y hy he
    rw [hpr (subset_closure hx), hpr (subset_closure hy)] at he
    exact hbij.injOn hx hy (congrArg pt (lam_inj a (hD (hin hx)) (hD (hin hy)) (OnePoint.coe_injective he)))
  · rw [hon]
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨x, hx, e⟩ := hbij.surjOn ⟨w, hw, rfl⟩
    exact ⟨x, hx, by rw [hpr (subset_closure hx)]; exact congrArg (fun w => pt (lam a w)) (OnePoint.coe_injective e)⟩
  · exact (OnePoint.continuous_coe.comp_continuousOn (hlc.mono subset_closure)).congr fun x hx => hpr (subset_closure hx)
  · rintro z hz -
    obtain ⟨z', hz', e⟩ := hz
    obtain rfl : z' = z := OnePoint.coe_injective e
    have h6 : DifferentiableAt ℂ l.liftMap z' := hdiff z' ⟨z', hz', rfl⟩ (OnePoint.coe_ne_infty _)
    have h7 : (mv l a).liftMap = fun w => lam a (l.liftMap w) := funext lift_mv
    show DifferentiableAt ℂ (mv l a).liftMap z'
    rw [h7]
    exact (hasDerivAt_lam (hD (h.ok.maps hz'))).differentiableAt.comp z' h6
  · intro x hx
    rw [h.dom]
    exact ⟨_, mem_image_of_mem _ (hin hx), rfl⟩
  · have hr : closure (mv l a).room = packed '' (lam a '' closure (points l.dom)) := by
      show closure (packed '' points (mv l a).dom) = _
      rw [h.dom]
      have hK : IsCompact (lam a '' closure (points l.dom)) := h.cpt.image_of_continuousOn ((lam_cont a).mono h.far)
      refine (closure_minimal (image_mono (image_mono subset_closure)) (hK.image hc).isClosed).antisymm ?_
      refine Subset.trans (image_mono ?_) (image_closure_subset_closure_image hc)
      exact ((lam_cont a).mono h.far).image_closure
    intro x hx
    rw [hr]
    obtain ⟨w, hw, -, e⟩ := h.pt_of hx
    exact ⟨_, ⟨w, hw, rfl⟩, by show _ = packed (lam a (unpack (l.chart x))); rw [e]⟩
  · intro x hx y hy he
    obtain ⟨w, hw, e1, e2⟩ := h.pt_of hx
    obtain ⟨w', hw', e1', e2'⟩ := h.pt_of hy
    have he : packed (lam a (unpack (l.chart x))) = packed (lam a (unpack (l.chart y))) := he
    rw [e2, e2'] at he
    have := lam_inj a (h.far hw) (h.far hw') (pk_injective (OnePoint.coe_injective he))
    exact h4.injOn hx hy (by rw [e1, e1', this])
  · have hr : closure (mv l a).room ⊆ packed '' (lam a '' closure (points l.dom)) := by
      show closure (packed '' points (mv l a).dom) ⊆ _
      rw [h.dom]
      exact closure_minimal (image_mono (image_mono subset_closure))
        ((h.cpt.image_of_continuousOn ((lam_cont a).mono h.far)).image hc).isClosed
    intro y hy
    obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hr hy
    obtain ⟨x, hx, e⟩ := h4.surjOn (show packed w ∈ closure l.room by rw [h.room]; exact ⟨w, hw, rfl⟩)
    refine ⟨x, hx, ?_⟩
    show packed (lam a (unpack (l.chart x))) = _
    rw [e, show unpack (packed w) = w from unpack_pk w]
  · have hL : ∀ z ∈ closure H \ {0}, l.liftMap z ∈ Far a := fun z hz => h.far (h.lift_mem hz.1)
    refine h5.1.add ?_
    have c1 : ContinuousOn (fun q : ℂ × ℂ => l.liftMap q.1) {z | z.1 ∈ closure H \ {0} ∧ z.2 ∈ closure H \ {0} ∧ z.1 ≠ z.2} :=
      h.ok.cont.comp continuousOn_fst fun q hq => hq.1
    have c2 : ContinuousOn (fun q : ℂ × ℂ => l.liftMap q.2) {z | z.1 ∈ closure H \ {0} ∧ z.2 ∈ closure H \ {0} ∧ z.1 ≠ z.2} :=
      h.ok.cont.comp continuousOn_snd fun q hq => hq.2.1
    have hne : ∀ q ∈ {z : ℂ × ℂ | z.1 ∈ closure H \ {0} ∧ z.2 ∈ closure H \ {0} ∧ z.1 ≠ z.2}, l.liftMap q.2 ≠ l.liftMap q.1 := fun q hq e =>
      hq.2.2 (h.ok.inj hq.2.1 hq.1 e).symm
    intro q hq
    have h6 := ((((lam_cont a).comp c2 fun q hq => hL _ hq.2.1).sub ((lam_cont a).comp c1 fun q hq => hL _ hq.1)).div (c2.sub c1)
      fun q hq => sub_ne_zero.2 (hne q hq)) q hq
    exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg)
      (f := fun q : ℂ × ℂ => (lam a (l.liftMap q.2) - lam a (l.liftMap q.1)) / (l.liftMap q.2 - l.liftMap q.1)) (x := q)
      (Complex.continuousAt_arg (quot_arg (lam_quot (hL _ hq.1) (hL _ hq.2.1) (hne q hq))).1) h6
  · intro z hz w hw hzw
    obtain ⟨h6, h7⟩ := h5.2 z hz w hw hzw
    have hL : ∀ z ∈ closure H \ {0}, l.liftMap z ∈ Far a := fun z hz => h.far (h.lift_mem hz.1)
    have hne : l.liftMap w - l.liftMap z ≠ 0 := sub_ne_zero.2 fun e => hzw (h.ok.inj hw hz e).symm
    have h8 := quot_arg (lam_quot (hL z hz) (hL w hw) (sub_ne_zero.1 hne))
    have h9 : (lam a (l.liftMap w) - lam a (l.liftMap z)) / (l.liftMap w - l.liftMap z) ≠ 0 := Complex.slitPlane_ne_zero h8.1
    refine ⟨?_, ?_⟩
    · rw [lift_mv, lift_mv]
      have := arg_mul h6 (arg_self h9)
      have e : (l.liftMap w - l.liftMap z) / (w - z) * ((lam a (l.liftMap w) - lam a (l.liftMap z)) / (l.liftMap w - l.liftMap z)) =
          (lam a (l.liftMap w) - lam a (l.liftMap z)) / (w - z) := by
        field_simp
      rwa [e] at this
    · show l.turn z w + _ = l.turn w z + _
      rw [h7, ← neg_sub (lam a (l.liftMap w)), ← neg_sub (l.liftMap w), neg_div_neg_eq]

/-- **The chart in the plane is the same.** -/
theorem Frr.chartAt_mv (h : Frr l a) {z z' : ℂ} (ha : z = z' + a) {x : Sph} (hx : x ∈ closure half) :
    (mv l a).chartAt z' x = l.chartAt z x := by
  obtain ⟨w, hw, e1, e2⟩ := h.pt_of hx
  show translate z' (expPacked (packed (lam a (unpack (l.chart x))))) = translate z (expPacked (l.chart x))
  rw [e2, e1, N29_5Fin.packed_eq, N29_5Fin.packed_eq, N34_5FinPrj.expPacked_pk, N34_5FinPrj.expPacked_pk, exp_lam (h.far hw)]
  show pt (Complex.exp w + a + z') = pt (Complex.exp w + z)
  rw [ha]; congr 1; ring

end IGBlueprint.Lib.N50_2Fin.LastZ
