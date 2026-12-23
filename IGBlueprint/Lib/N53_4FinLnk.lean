import IGBlueprint.Lib.N53_4FinVwA

/-!
# Node 53.4: the clock of the filling and the clock of the concatenated path

`Lnk d Y θ`: the domain at zero of the filling `Y` at the time `u` is the domain of the lift `d` at the physical time `θ u`, and `θ` is onto.
`Fld.link`: this follows from the erasure of 53.1.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Real Classical

namespace IGBlueprint.Lib.N53_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N62_7Fin (Clocked Clk exists_clocked)

/-- The past of a path in its clock. -/
theorem past_img {F : ℝ → Sph} {χ : ℝ → ℝ} (h : Clocked F χ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    ((Curve.ofFun F).part 0 (χ u)).trace = F '' Icc 0 u := by
  have hc := h.maps hu
  rw [N15_1.trace_part _ le_rfl hc.1 hc.2]
  ext x; constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨v, hv, rfl⟩ := h.surj ⟨hr.1, hr.2.trans hc.2⟩
    rcases le_total v u with h1 | h1
    · exact ⟨v, ⟨hv.1, h1⟩, (h.run v hv).symm⟩
    · have h2 : χ v = χ u := le_antisymm hr.2 (h.mono hu hv h1)
      exact ⟨u, ⟨hu.1, le_rfl⟩, by rw [h2, h.run u hu]⟩
  · rintro ⟨v, hv, rfl⟩
    have hv' : v ∈ Icc (0:ℝ) 1 := ⟨hv.1, hv.2.trans hu.2⟩
    exact ⟨χ v, ⟨(h.maps hv').1, h.mono hv' hu hv.2⟩, h.run v hv'⟩

/-- The survivor at the origin is the component of the origin. -/
theorem surv_zero (c : Curve) (u : ℝ) : c.survivor univ (pt 0) u =
    if pt 0 ∈ (c.part 0 u).trace then ∅ else zeroComponent (c.part 0 u).trace := by
  unfold Curve.survivor activeRegion
  split_ifs with h
  · rfl
  rw [← compl_eq_univ_sdiff]
  have ho : IsOpen (c.part 0 u).traceᶜ := (N9_8.isClosed_trace _).isOpen_compl
  ext x; constructor
  · rintro ⟨hx, h1⟩
    have h2 : pt 0 ∈ connectedComponentIn (c.part 0 u).traceᶜ x := by
      have h3 : IsPreconnected (insert (pt 0) (connectedComponentIn (c.part 0 u).traceᶜ x)) :=
        isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset h1 subset_closure)
      exact h3.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hx))
        (insert_subset h (connectedComponentIn_subset _ _)) (mem_insert _ _)
    unfold zeroComponent
    rw [← connectedComponentIn_eq h2]; exact mem_connectedComponentIn hx
  · intro hx
    have h1 := connectedComponentIn_subset _ _ hx
    refine ⟨h1, ?_⟩
    rw [← connectedComponentIn_eq hx]
    exact subset_closure (mem_connectedComponentIn h)

theorem zero_ne_pole : pt 0 ∉ ({pole} : Set Sph) := fun h => OnePoint.coe_ne_infty _ (mem_singleton_iff.1 h)

theorem zero_pole : zeroComponent {pole} = pt '' univ := by
  rw [← zero_img (A := {pole}) (Y := ∅) (fun w => ⟨fun h => absurd (mem_singleton_iff.1 h) (OnePoint.coe_ne_infty _), fun h => absurd h (notMem_empty _)⟩) rfl
    (notMem_empty _), compl_empty, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]

/-- The filling and the lift. -/
structure Lnk (d : InwardLift) (Y : Curve) (θ : ℝ → ℝ) : Prop where
  mono : MonotoneOn θ (Ioo 0 1)
  surj : SurjOn θ (Ioo 0 1) univ
  dom : ∀ u ∈ Ioo (0:ℝ) 1, zeroComponent (Y.part 0 u).trace = pt '' d.dom (θ u)

/-- The ends of the filling. -/
structure Flow (Y : Curve) : Prop where
  start : Y.run 0 = pole
  finish : Y.run 1 = pt 0
  mid : ∀ u ∈ Ioo (0:ℝ) 1, Y.run u ≠ pole ∧ Y.run u ≠ pt 0

variable {K : ℝ} {G : HGraph} {p : Seed} {z : SeedList} {h : WPField p.r}

theorem Fld.flow (H : Fld K G p z h) : Flow ((lowVisits K G p z).path h) := by
  obtain ⟨-, h1⟩ := H.cone
  obtain ⟨⟨⟨-, -, -, -, -, -, -, -, -, -, a1, a2, a3⟩, -⟩, h2, -⟩ := h1 0
  rw [h2] at a1 a2 a3
  exact ⟨a1, a2, fun u hu => ⟨fun e => disjoint_left.1 a3 ⟨u, hu, rfl⟩ (.inr e), fun e => disjoint_left.1 a3 ⟨u, hu, rfl⟩ (.inl e)⟩⟩

/-- The trace of a filling up to a time. -/
theorem Flow.zero_off {Y : Curve} (hY : Flow Y) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : pt 0 ∉ (Y.part 0 u).trace := by
  rw [N15_1.trace_part _ le_rfl hu.1.le hu.2.le]
  rintro ⟨r, hr, e⟩
  rcases hr.1.eq_or_lt with h0 | h0
  · rw [← h0, hY.start] at e; exact absurd e.symm (OnePoint.coe_ne_infty _)
  · exact (hY.mid r ⟨h0, hr.2.trans_lt hu.2⟩).2 e

/-- **The erasure links the two clocks.** -/
theorem Fld.link (H : Fld K G p z h) {T : Set Lens} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} (R : Str' K p h.rep T φ S) (hO : (prj S).valid) :
    ∃ θ, Lnk (prj S) ((lowVisits K G p z).path h) θ := by
  set Y := (lowVisits K G p z).path h with hYd
  have hY : Flow Y := H.flow
  have RR := R.run
  obtain ⟨-, h1⟩ := H.cone
  obtain ⟨-, -, ⟨τ, ⟨-, hτm, hτs⟩, -, -, hτ⟩, -⟩ := h1 0
  have hX : (lowStrip K p ((lowVisits K G p z).liftField h 0)).map expPacked = Curve.ofFun (estp S) := by
    have e1 : (lowVisits K G p z).liftField h 0 = h.rep := by
      show shift h.rep (((0:ℤ):ℝ) * p.r) = h.rep
      rw [Int.cast_zero, zero_mul]; exact N25_2Pin.shift_zero _
    rw [e1, R.eq]; exact RR.map_exp
  have hτ : ∀ s ∈ Icc (0:ℝ) 1, Y.survivor univ (pt 0) s = (Curve.ofFun (estp S)).survivor univ (pt 0) (τ s) := fun s hs => by
    rw [← hX]; exact (hτ s hs).1
  have hτm : MonotoneOn τ (Icc 0 1) := hτm
  have hτs : τ '' Icc 0 1 = Icc 0 1 := hτs
  obtain ⟨χ, hχ⟩ := exists_clocked (F := estp S) (estp_cont RR.cS RR.top RR.bot)
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the domain of the path at a finite time
  have dX : ∀ t : ℝ, (Curve.ofFun (estp S)).survivor univ (pt 0) (χ (Real.sigmoid t)) = pt '' (prj S).dom t := fun t => by
    have hs := sig_mem t
    have e1 := past_img hχ (Ioo_subset_Icc_self hs)
    have hiff : ∀ w : ℂ, pt w ∈ estp S '' Icc 0 (Real.sigmoid t) ↔ w ∈ (prj S).X '' Iic t := fun w => by
      constructor
      · rintro ⟨v, hv, e⟩
        rcases hv.1.eq_or_lt with h0 | h0
        · rw [← h0, estp_zero] at e; exact absurd e (OnePoint.infty_ne_coe _)
        · have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨h0, hv.2.trans_lt hs.2⟩
          rw [estp_mid _ hv'] at e
          refine ⟨N29_5Fin.lt v, ?_, OnePoint.coe_injective e⟩
          have h5 := hv.2; rw [← sig_lt hv'] at h5
          exact Real.sigmoid_le_iff.1 h5
      · rintro ⟨r, hr, rfl⟩
        refine ⟨Real.sigmoid r, ⟨Real.sigmoid_nonneg _, Real.sigmoid_monotone hr⟩, ?_⟩
        rw [estp_mid _ (sig_mem r), lt_sig]; rfl
    have h0 := Run'.zero_off (S := S) t
    rw [surv_zero, e1, ite_eq_right (fun h2 => h0 ((hiff 0).1 h2))]
    exact (zero_img hiff ⟨0, ⟨le_rfl, hs.1.le⟩, estp_zero S⟩ h0).symm
  -- the times inside
  have hin : ∀ u ∈ Ioo (0:ℝ) 1, ∃ t : ℝ, χ (Real.sigmoid t) = τ u := fun u hu => by
    have huI := Ioo_subset_Icc_self hu
    obtain ⟨v, hv, e⟩ := hχ.surj (hτs ▸ mem_image_of_mem τ huI)
    have hs := hτ u huI
    rw [surv_zero, ite_eq_right (hY.zero_off hu)] at hs
    have h3 : v ≠ 0 := by
      rintro rfl
      have hz : χ 0 = 0 := by
        obtain ⟨u, hu, e⟩ := hχ.surj h01
        exact le_antisymm (e ▸ hχ.mono h01 hu hu.1) (hχ.maps h01).1
      obtain ⟨w, hw⟩ := H.fill.2.2.2.2.2.2.2 0 u le_rfl hu.1 hu.2.le
      have hw : w ∈ (Y.part 0 u).finiteTrace := interior_subset hw
      have h5 : pt w ∉ zeroComponent (Y.part 0 u).trace := fun h6 => connectedComponentIn_subset _ _ h6 hw
      refine h5 ?_
      have e2 := past_img hχ h01
      rw [← e] at hs
      rw [hs, surv_zero, e2, Icc_self, image_singleton, estp_zero, ite_eq_right zero_ne_pole, zero_pole]
      exact mem_image_of_mem _ (mem_univ _)
    have h4 : v ≠ 1 := by
      rintro rfl
      have h5 : pt 0 ∈ zeroComponent (Y.part 0 u).trace := mem_connectedComponentIn (hY.zero_off hu)
      have e2 := past_img hχ h11
      rw [hs, ← e, surv_zero, e2, ite_eq_left ⟨1, h11, estp_one S⟩] at h5
      exact h5
    have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hv.1 h3.symm, lt_of_le_of_ne hv.2 h4⟩
    exact ⟨N29_5Fin.lt v, by rw [sig_lt hv', e]⟩
  choose! θ hθ using hin
  have hdom : ∀ u ∈ Ioo (0:ℝ) 1, zeroComponent (Y.part 0 u).trace = pt '' (prj S).dom (θ u) := fun u hu => by
    have hs := hτ u (Ioo_subset_Icc_self hu)
    rw [surv_zero, ite_eq_right (hY.zero_off hu), ← hθ u hu, dX] at hs
    exact hs
  have hinj : ∀ {t t' : ℝ}, (prj S).dom t ⊆ (prj S).dom t' → t' ≤ t := fun {t t'} h2 => not_lt.1 fun h3 =>
    (hO.2.2.2.2.2.1 t t' h3).2 h2
  refine ⟨θ, fun u hu v hv huv => hinj ?_, fun t _ => ?_, hdom⟩
  · have h2 : pt '' (prj S).dom (θ v) ⊆ pt '' (prj S).dom (θ u) := by
      rw [← hdom u hu, ← hdom v hv]
      refine connectedComponentIn_mono _ (compl_subset_compl.2 ?_)
      rw [N15_1.trace_part _ le_rfl hu.1.le hu.2.le, N15_1.trace_part _ le_rfl hv.1.le hv.2.le]
      exact image_mono (Icc_subset_Icc_right huv)
    exact (image_subset_image_iff OnePoint.coe_injective).1 h2
  · obtain ⟨u, hu, e⟩ : χ (Real.sigmoid t) ∈ τ '' Icc 0 1 := by
      rw [hτs]; exact hχ.maps (Ioo_subset_Icc_self (sig_mem t))
    have hne : (prj S).dom t ≠ univ ∧ (0:ℂ) ∈ (prj S).dom t := by
      refine ⟨fun h2 => ?_, Run'.dom_zero t⟩
      have h3 : (prj S).X t ∈ (prj S).dom t := h2 ▸ mem_univ _
      exact connectedComponentIn_subset _ _ h3 ⟨t, mem_Iic.2 le_rfl, rfl⟩
    have hs := hτ u hu
    rw [e, dX, surv_zero] at hs
    have hu0 : u ≠ 0 := by
      rintro rfl
      have e2 : (Y.part 0 0).trace = {pole} := by
        rw [N15_1.trace_part _ le_rfl le_rfl zero_le_one, Icc_self, image_singleton, hY.start]
      rw [e2, ite_eq_right zero_ne_pole, zero_pole] at hs
      exact hne.1 (image_injective.2 OnePoint.coe_injective hs.symm)
    have hu1 : u ≠ 1 := by
      rintro rfl
      rw [ite_eq_left] at hs
      · have := mem_image_of_mem pt hne.2; rw [← hs] at this; exact this
      · rw [N15_1.trace_part _ le_rfl zero_le_one le_rfl]; exact ⟨1, h11, hY.finish⟩
    have hu' : u ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hu.1 hu0.symm, lt_of_le_of_ne hu.2 hu1⟩
    rw [ite_eq_right (hY.zero_off hu'), hdom u hu'] at hs
    have h2 := image_injective.2 OnePoint.coe_injective hs
    exact ⟨u, hu', le_antisymm (hinj h2.ge) (hinj h2.le)⟩

end IGBlueprint.Lib.N53_4Fin
