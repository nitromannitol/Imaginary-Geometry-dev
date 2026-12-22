import IGBlueprint.Lib.N39_2FinDuo
import IGBlueprint.Lib.N39_2FinFork
import IGBlueprint.Lib.N32_1FinChart
import IGBlueprint.Lib.N1_1Curve
import IGBlueprint.Lib.N29_5FinLens

/-!
# Node 39.2: the pocket of a cell

For a cell of `Duo f g` which is closed at a finite time, `Qs z f g …` is the image of the inside of the cell under
`w ↦ exp w + z`. It is a Jordan disc (`Qs_disk`), a component of the complement of every set between its boundary and the two
whole rays (`Qs_comp`), and it lies on the upper side of `f` and on the lower side of `g` (`side_f`, `side_g`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N39_2Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2 IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N28_4Fin (pass)

/-- The bounded side of a Jordan curve is a Jordan disc. -/
theorem jordanDisk_of {Γ : Set ℂ} (hΓ : LQGMetric.JordanMap.IsJordanCurve Γ) {p : ℂ} (hp : p ∈ Γᶜ)
    (hb : IsBounded (connectedComponentIn Γᶜ p)) : JordanDisk (pt '' connectedComponentIn Γᶜ p) := by
  obtain ⟨φ, hc, hi, hd, -, hball, -⟩ := InteractingSLE.Foundations.Schoenflies.schoenflies_disc hΓ hp hb
  have hcl : closure disc = pt '' closedBall (0 : ℂ) 1 := by
    show closure (pt '' ball (0 : ℂ) 1) = _
    rw [N29_5Fin.closure_pt_image isBounded_ball, closure_ball _ one_ne_zero]
  have ho : IsOpen (connectedComponentIn Γᶜ p) :=
    (InteractingSLE.WangWu.isClosed_of_isJordanCurve hΓ).isOpen_compl.connectedComponentIn
  set F : SphereMap := fun x => pt (φ (value x)) with hF
  have hFc : ContinuousOn F (closure disc) := by
    rw [hcl]
    rintro _ ⟨w, hw, rfl⟩
    have h1 : ContinuousWithinAt φ (closedBall 0 1) (value (pt w)) := hc w hw
    have h2 : MapsTo value (pt '' closedBall (0 : ℂ) 1) (closedBall 0 1) := by rintro _ ⟨v, hv, rfl⟩; exact hv
    exact OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt
      (h1.comp (N1_1.continuousAt_value w).continuousWithinAt h2)
  have hFi : InjOn F (closure disc) := by
    rw [hcl]
    rintro _ ⟨w, hw, rfl⟩ _ ⟨v, hv, rfl⟩ h
    exact congrArg pt (hi hw hv (OnePoint.coe_injective h))
  refine ⟨F, ⟨⟨⟨OnePoint.isOpenMap_coe _ isOpen_ball,
    ((convex_ball (0 : ℂ) 1).isConnected (nonempty_ball.2 one_pos)).image _ OnePoint.continuous_coe.continuousOn⟩,
    ⟨OnePoint.isOpenMap_coe _ ho, (isConnected_connectedComponentIn_iff.2 hp).image _
      OnePoint.continuous_coe.continuousOn⟩, ⟨?_, hFi.mono subset_closure, ?_⟩, hFc.mono subset_closure, ?_⟩, hFc⟩, hFi⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨φ w, hball ▸ ⟨w, hw, rfl⟩, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    rw [← hball] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact ⟨pt v, ⟨v, hv, rfl⟩, rfl⟩
  · rintro w ⟨v, hv, he⟩ -
    obtain rfl := OnePoint.coe_injective he
    exact hd.differentiableAt (isOpen_ball.mem_nhds hv)

variable {f g : ℝ → ℂ} {s₀ s₁ t₀ t₁ : ℝ} {z : ℂ}

/-- The map from the diamond to the plane. -/
def Em (z w : ℂ) : ℂ := Complex.exp (unpk w) + z

/-- The pocket of a cell. -/
def Qs (z : ℂ) (f g : ℝ → ℂ) (s₀ s₁ t₀ t₁ : ℝ) : Set ℂ := Em z '' jordanIn (loop f g s₀ s₁ t₀ t₁)

theorem Em_pk (z w : ℂ) : Em z (pk w) = Complex.exp w + z := by rw [Em, unpk_pk]

section
variable (D : Duo f g) (C : Cell f g s₀ s₁ t₀ t₁) (h1 : s₁ < 1)
include D C h1

theorem ends_in : s₀ ∈ Ioo (0 : ℝ) 1 ∧ s₁ ∈ Ioo (0 : ℝ) 1 ∧ t₀ ∈ Ioo (0 : ℝ) 1 ∧ t₁ ∈ Ioo (0 : ℝ) 1 := by
  have h0 := D.cell_start C
  have a0 : s₀ ∈ Ioo (0 : ℝ) 1 := ⟨h0, C.slt.trans h1⟩
  have a1 : s₁ ∈ Ioo (0 : ℝ) 1 := ⟨h0.trans C.slt, h1⟩
  exact ⟨a0, a1, mem_Ioo_of_Diam C.t0I (C.opening ▸ lineArc_mem a0), mem_Ioo_of_Diam C.t1I (C.closing ▸ lineArc_mem a1)⟩

theorem loop_Diam : loop f g s₀ s₁ t₀ t₁ ⊆ Diam := by
  obtain ⟨a0, a1, b0, b1⟩ := ends_in D C h1
  rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
  · exact lineArc_mem ⟨a0.1.trans_le hs.1, hs.2.trans_lt a1.2⟩
  · exact lineArc_mem ⟨b0.1.trans_le hs.1, hs.2.trans_lt b1.2⟩

theorem cl_mem {w : ℂ} (hw : w ∈ closure (jordanIn (loop f g s₀ s₁ t₀ t₁))) : w ∈ Diam ∧ unpk w ∈ Mid f g := by
  have hJ := C.jordan D.pf D.pg
  have hD : w ∈ Diam := by
    rw [InteractingSLE.WangWu.closure_jordanIn hJ] at hw
    rcases hw with hw | hw
    · exact C.inside_Diam hw
    · exact loop_Diam D C h1 hw
  have h2 := C.closed_adm D.pf D.pg D.b1 hw
  refine ⟨hD, fun h => h2.2.1 ⟨_, h, pk_unpk hD⟩, fun h => h2.2.2 ⟨_, h, pk_unpk hD⟩⟩

theorem Em_cont : ContinuousOn (Em z) (closure (jordanIn (loop f g s₀ s₁ t₀ t₁))) :=
  (Complex.continuous_exp.comp_continuousOn (continuousOn_unpk.mono fun _ hw => (cl_mem D C h1 hw).1)).add
    continuousOn_const

theorem Em_inj : InjOn (Em z) (closure (jordanIn (loop f g s₀ s₁ t₀ t₁))) := by
  intro w hw v hv h
  have h2 := cl_mem D C h1 hw
  have h3 := cl_mem D C h1 hv
  have := D.adm_inj h2.2 h3.2 (add_right_cancel h)
  rw [← pk_unpk h2.1, this, pk_unpk h3.1]

omit h1 in
theorem mem_Q {v : ℂ} (hv : v ∈ Qs z f g s₀ s₁ t₀ t₁) : ∃ w ∈ Gap f g, v = Complex.exp w + z := by
  obtain ⟨u, hu, rfl⟩ := hv
  obtain ⟨w, hw, rfl⟩ := C.inside_gap D.pf D.pg D.b1 hu
  exact ⟨w, hw, Em_pk z w⟩

omit h1 in
theorem Qs_open : IsOpen (Qs z f g s₀ s₁ t₀ t₁) := by
  have hJ := C.jordan D.pf D.pg
  have h2 : Qs z f g s₀ s₁ t₀ t₁ = (· + z) '' (Complex.exp '' (pk ⁻¹' jordanIn (loop f g s₀ s₁ t₀ t₁))) := by
    rw [image_image]
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hD := C.inside_Diam hu
      exact ⟨unpk u, by rw [mem_preimage, pk_unpk hD]; exact hu, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨pk w, hw, Em_pk z w⟩
  rw [h2]
  exact (Homeomorph.addRight z).isOpenMap _ (Complex.isOpenMap_exp _
    ((InteractingSLE.WangWu.isOpen_jordanIn hJ).preimage continuous_pk))

theorem Qs_jordan : LQGMetric.JordanMap.IsJordanCurve (Em z '' loop f g s₀ s₁ t₀ t₁) ∧
    ∀ c ∈ Qs z f g s₀ s₁ t₀ t₁, c ∈ (Em z '' loop f g s₀ s₁ t₀ t₁)ᶜ ∧
      connectedComponentIn (Em z '' loop f g s₀ s₁ t₀ t₁)ᶜ c = Qs z f g s₀ s₁ t₀ t₁ := by
  have hJ := C.jordan D.pf D.pg
  have key := fun p hp => image_jordanIn hJ (Em_cont (z := z) D C h1) (Em_inj (z := z) D C h1) (Qs_open D C) (p := p) hp
  obtain ⟨p, hp⟩ := (InteractingSLE.WangWu.JordanSides hJ).2.2.2.1
  refine ⟨(key p hp).1, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (key p hp).2

theorem Qs_closure : closure (Qs z f g s₀ s₁ t₀ t₁) = Em z '' closure (jordanIn (loop f g s₀ s₁ t₀ t₁)) := by
  have hJ := C.jordan D.pf D.pg
  have hK : IsCompact (closure (jordanIn (loop f g s₀ s₁ t₀ t₁))) :=
    (InteractingSLE.WangWu.isBounded_jordanIn hJ).isCompact_closure
  exact (closure_minimal (image_mono subset_closure) (hK.image_of_continuousOn (Em_cont D C h1)).isClosed).antisymm
    (Em_cont D C h1).image_closure

theorem Qs_bounded : IsBounded (Qs z f g s₀ s₁ t₀ t₁) := by
  have hJ := C.jordan D.pf D.pg
  have hK : IsCompact (closure (jordanIn (loop f g s₀ s₁ t₀ t₁))) :=
    (InteractingSLE.WangWu.isBounded_jordanIn hJ).isCompact_closure
  exact (hK.image_of_continuousOn (Em_cont D C h1)).isBounded.subset (image_mono subset_closure)

theorem Qs_nonempty : (Qs z f g s₀ s₁ t₀ t₁).Nonempty :=
  ((InteractingSLE.WangWu.JordanSides (C.jordan D.pf D.pg)).2.2.2.1).image _

theorem Qs_disk : JordanDisk (pt '' Qs z f g s₀ s₁ t₀ t₁) := by
  obtain ⟨c, hc⟩ := Qs_nonempty (z := z) D C h1
  obtain ⟨h2, h3⟩ := Qs_jordan (z := z) D C h1
  have h4 := jordanDisk_of h2 (h3 c hc).1 (by rw [(h3 c hc).2]; exact Qs_bounded D C h1)
  rwa [(h3 c hc).2] at h4

omit h1 in
/-- The pocket misses the seed and the two rays. -/
theorem Qs_off : Disjoint (Qs z f g s₀ s₁ t₀ t₁)
    (insert z (range (fun s => Complex.exp (f s) + z) ∪ range fun t => Complex.exp (g t) + z)) := by
  rw [Set.disjoint_left]
  intro v hv hv'
  obtain ⟨w, hw, rfl⟩ := mem_Q D C hv
  have hm := D.gap_mid hw
  rcases hv' with h | ⟨s, h⟩ | ⟨s, h⟩
  · exact Complex.exp_ne_zero w (by simpa using h)
  · have := D.adm_inj (D.mid_f s) hm (add_right_cancel h)
    exact (range_notMem_sides D.pf s).1 (this ▸ hw.1)
  · have := D.adm_inj (D.mid_g s) hm (add_right_cancel h)
    exact (range_notMem_sides D.pg s).2 (this ▸ hw.2)

theorem Qs_isConn : IsPreconnected (Qs z f g s₀ s₁ t₀ t₁) :=
  (InteractingSLE.WangWu.isPreconnected_jordanIn (C.jordan D.pf D.pg)).image _ ((Em_cont D C h1).mono subset_closure)

/-- **The pocket is a component of the complement.** -/
theorem Qs_comp {K : Set ℂ} (hK : Em z '' loop f g s₀ s₁ t₀ t₁ ⊆ K) (hK' : Disjoint (Qs z f g s₀ s₁ t₀ t₁) K) {c : ℂ}
    (hc : c ∈ Qs z f g s₀ s₁ t₀ t₁) : connectedComponentIn Kᶜ c = Qs z f g s₀ s₁ t₀ t₁ := by
  have h2 : Qs z f g s₀ s₁ t₀ t₁ ⊆ Kᶜ := fun v hv => Set.disjoint_left.1 hK' hv
  refine Subset.antisymm ?_ ((Qs_isConn D C h1).subset_connectedComponentIn hc h2)
  rw [← ((Qs_jordan D C h1).2 c hc).2]
  exact connectedComponentIn_mono c (compl_subset_compl.2 hK)

/-- Near a boundary point the pocket is seen in the log plane near the lift of this point. -/
theorem near_lift {w : ℂ} (hw : pk w ∈ closure (jordanIn (loop f g s₀ s₁ t₀ t₁))) {A : Set ℂ} (hA : A ∈ 𝓝 w) :
    ∀ᶠ v in 𝓝 (Complex.exp w + z), v ∈ Qs z f g s₀ s₁ t₀ t₁ → ∃ u ∈ A, u ∈ Gap f g ∧ v = Complex.exp u + z := by
  have hJ := C.jordan D.pf D.pg
  set R := jordanIn (loop f g s₀ s₁ t₀ t₁) with hR
  have hK : IsCompact (closure R) := (InteractingSLE.WangWu.isBounded_jordanIn hJ).isCompact_closure
  have hG := Em_cont (z := z) D C h1
  have hi := Em_inj (z := z) D C h1
  set I := Function.invFunOn (Em z) (closure R) with hI
  have hIG : ∀ u ∈ closure R, I (Em z u) = u := fun u hu => hi.leftInvOn_invFunOn hu
  have hIc : ContinuousOn I (Em z '' closure R) := continuousOn_invFunOn hK hG hi
  have h2 := hIc (Em z (pk w)) ⟨_, hw, rfl⟩
  have h3 : pk '' A ∈ 𝓝 (I (Em z (pk w))) := by rw [hIG _ hw]; exact isOpenMap_pk.image_mem_nhds hA
  have h4 := eventually_nhdsWithin_iff.1 (h2 h3)
  rw [Em_pk] at h4
  filter_upwards [h4] with v hv hvQ
  obtain ⟨u, hu, rfl⟩ := hvQ
  obtain ⟨u', hu', he⟩ := hv ⟨u, subset_closure hu, rfl⟩
  rw [hIG _ (subset_closure hu)] at he
  obtain ⟨u'', hu'', he'⟩ := C.inside_gap D.pf D.pg D.b1 hu
  obtain rfl := pk_injective (he.trans he'.symm)
  exact ⟨u', hu', hu'', by rw [← he, Em_pk]⟩

theorem lift_f {s : ℝ} (h : Complex.exp (f s) + z ∈ closure (Qs z f g s₀ s₁ t₀ t₁)) :
    pk (f s) ∈ closure (jordanIn (loop f g s₀ s₁ t₀ t₁)) := by
  rw [Qs_closure D C h1] at h
  obtain ⟨u, hu, he⟩ := h
  have h2 := cl_mem D C h1 hu
  rw [← D.adm_inj h2.2 (D.mid_f s) (add_right_cancel he), pk_unpk h2.1]
  exact hu

theorem lift_g {s : ℝ} (h : Complex.exp (g s) + z ∈ closure (Qs z f g s₀ s₁ t₀ t₁)) :
    pk (g s) ∈ closure (jordanIn (loop f g s₀ s₁ t₀ t₁)) := by
  rw [Qs_closure D C h1] at h
  obtain ⟨u, hu, he⟩ := h
  have h2 := cl_mem D C h1 hu
  rw [← D.adm_inj h2.2 (D.mid_g s) (add_right_cancel he), pk_unpk h2.1]
  exact hu

/-- **The pocket is on the upper side of the first ray.** -/
theorem side_f {s : ℝ} (h : Complex.exp (f s) + z ∈ closure (Qs z f g s₀ s₁ t₀ t₁)) {F : Flattening}
    (hF : F.straight (pass fun s => Complex.exp (f s) + z) s) :
    ∀ᶠ v in 𝓝 (Complex.exp (f s) + z), v ∈ Qs z f g s₀ s₁ t₀ t₁ → 0 < (F.F v).im := by
  have h2 := N32_1Fin.line_sides (z := z) D.pf hF
  filter_upwards [near_lift D C h1 (lift_f D C h1 h) h2] with v hv hvQ
  obtain ⟨u, hu, hug, rfl⟩ := hv hvQ
  exact hu.1.2 hug.1

/-- **The pocket is on the lower side of the second ray.** -/
theorem side_g {s : ℝ} (h : Complex.exp (g s) + z ∈ closure (Qs z f g s₀ s₁ t₀ t₁)) {F : Flattening}
    (hF : F.straight (pass fun s => Complex.exp (g s) + z) s) :
    ∀ᶠ v in 𝓝 (Complex.exp (g s) + z), v ∈ Qs z f g s₀ s₁ t₀ t₁ → (F.F v).im < 0 := by
  have h2 := N32_1Fin.line_sides (z := z) D.pg hF
  filter_upwards [near_lift D C h1 (lift_g D C h1 h) h2] with v hv hvQ
  obtain ⟨u, hu, hug, rfl⟩ := hv hvQ
  exact hu.2.2 hug.2

end
end IGBlueprint.Lib.N39_2Fin
