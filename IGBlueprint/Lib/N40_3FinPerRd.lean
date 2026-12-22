import IGBlueprint.Lib.N40_3FinPerSet

/-!
# Node 40.3: a run is read from its field after a landing

`run_read`: `run_seat` for all charts of a landing.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N40_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P2
open IGBlueprint.Lib.N28_2P3 IGBlueprint.Lib.N40_2Rep
open IGBlueprint.Lib.N27_1Fin (phys)

variable {p : Seed} {S : List (ℝ × ℤ)} {j : ℕ} {θ K v : ℝ} {E : Side} {V : Window} {l : Sheet} {D : Set ℂ}
variable {Ω : Type} [MeasurableSpace Ω] {J : Measure Ω} [IsProbabilityMeasure J] {Φ : Ω → St × DiskPair} {b : Ω → PlaneRay}
  {h : Ω → PlaneField}

/-- After every landing at the time `τ` in the region `D` the ray is read from its field. -/
def Lnr (p : Seed) (l : Sheet) (D : Set ℂ) (u : ℂ) (N : Nest) (τ T : ℝ) (b : PlaneRay) (h : PlaneField) : Prop :=
  ∀ (E' : Side) (χ : ℂ → ℂ) (α : ℂ → ℝ), Lands D (b.trace τ) u N E' b.η τ χ → Lift H χ α →
    ∃ τ' ∈ Ioc τ T, LandRead p.q N E' χ α (l.field (win D) p h) b.η τ τ'

/-- The time `τ` is a first return of the plane ray. -/
def Fst (b : PlaneRay) (τ : ℝ) : Prop := ∃ q < τ, b.η τ ∈ b.trace q ∧ ∀ v ∈ Ioo q τ, b.η v ∉ b.trace q

theorem run_read (hp : p.sector K) (hk : flowing p.q) (hs : N40_2Rep.Stage p S j θ) (hX : Dat p S j V J Φ b h)
    (hv : -2 < v) (hz : l.z = 0) (hD : IsOpen D) (hDV : D ⊆ points V) (hl : l.over (win D)) (u : ℂ) {N : Nest}
    (hN : N.valid) :
    ∀ᵐ x ∂J, Seen p (Φ x).1.2.2.2.2 (b x) (Φ x).1.2.2.1 E v D → Fst (b x) (Φ x).1.2.2.1 →
      Lnr p l D u N (Φ x).1.2.2.1 ((b x).exitTime V) (b x) (h x) := by
  obtain ⟨A, hA, hAN⟩ := shrink_goal N hN
  have h1 : ∀ᵐ x ∂J, ∀ r : ℚ, (r : ℝ) ∈ Ioo 0 fullTurn → Ste p S j E v D u (reouter N A) r (Φ x).1 (b x) →
      Rd p l V D u (reouter N A) E v r (Φ x).1.2.2.1 (b x) (h x) := by
    refine ae_all_iff.2 fun r => ?_
    by_cases hr : (r : ℝ) ∈ Ioo 0 fullTurn
    · exact (run_seat hp hk hs hX hv hz hD hDV hl u hA hr).mono fun x hx _ => hx
    · exact ae_of_all _ fun _ h => absurd h hr
  filter_upwards [h1, hX.ae] with x hy hx hS hret E' χ α hLa hα
  set τ := (Φ x).1.2.2.1 with hτ
  have hg : (b x).geometricTo ((b x).exitTime V) := hx.held.gen _
  have hlt := hx.lt
  have hEE : E' = E := by
    have h2 := side_goal (b x) τ D u N E' χ hx.good hret hD hN hLa
    rw [hS.X] at h2
    have hπ : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
    cases E <;> cases E' <;> first | rfl | (simp [Side.select] at h2; exact absurd h2 (by linarith))
  subst hEE
  obtain ⟨r, hr, hrB, G, β, hI, hG⟩ := chart_off p.ρ E' hg hlt hN hA hAN hLa (B := range (Φ x).1.2.2.2.2.gap)
    (finite_range _)
  have hK := N24_3Fin.hull_trace hg hlt.le
  have hoz : 0 < (opn p.ρ r E' (b x) τ).z.im := one_pos
  have hop : IsOpen (seen D ((b x).trace τ) (opn p.ρ r E' (b x) τ)) :=
    (phys_cont hK hoz).isOpen_inter_preimage (isOpen_Hp _) hD
  have hGH : MapsTo G H (seen D ((b x).trace τ) (opn p.ρ r E' (b x) τ)) := fun w hw =>
    connectedComponentIn_subset _ _ (hI.bij.mapsTo hw)
  have hiH : Complex.I ∈ H := by show 0 < Complex.I.im; simp
  have hAO : A.valid := hA.2.2.1
  have hflat : ∀ t ∈ Ioo A.l A.r, (t : ℂ) ∈ closure (points A.inside) := fun t ht =>
    N28_2P2.flat_mem_closure hAO (Ioo_subset_Icc_self ht)
  have hχD : ∀ w ∈ Hb A, χ w ∈ D := by
    rintro w (hw | ⟨t, ht, rfl⟩)
    · exact (connectedComponentIn_subset _ _ (hLa.bij.mapsTo hw)).1
    · rcases hAN (hflat t ht) with h4 | ⟨t', ht', h4⟩
      · exact absurd (show 0 < ((t : ℝ) : ℂ).im from h4) (by simp)
      · rw [← h4]
        exact hLa.maps (N28_2P2.flat_mem_closure hN.2.2.1 (Ioo_subset_Icc_self ht'))
  have hphI : phys ((b x).trace τ) (opn p.ρ r E' (b x) τ) (G Complex.I) = u := by
    rw [(hG _ (Or.inl hiH)).2]; exact hLa.base
  have hSt : Ste p S j E' v D u (reouter N A) r (Φ x).1 (b x) := by
    refine ⟨hx.held, hS, fun i hi => hrB ⟨i, hi⟩, ?_⟩
    intro z B β' hI' hzu w hw
    have hz' : z ∈ seen D ((b x).trace τ) (opn p.ρ r E' (b x) τ) := by
      rw [← hI'.base]
      exact connectedComponentIn_subset _ _ (hI'.bij.mapsTo hiH)
    have hzG : z = G Complex.I := phys_injOn hK hoz hz'.1 (hGH hiH).1 (hzu.trans hphI.symm)
    rw [hzG] at hI'
    obtain ⟨b1, b2⟩ := inlay_unique hA hop (fun w hw => hw.1.1) hI hI'
    have hBG : B w = G w := by
      rcases hw with hw | ⟨t, ht, rfl⟩
      · exact (b1 hw).symm
      · exact (b2 (hflat t ht)).symm
    rw [hBG, (hG w hw).2]
    exact ⟨(hG w hw).1, hχD w hw⟩
  have h5 := hy r hr hSt (G Complex.I) G β α (hGH hiH) hphI hI
    (lift_congr hα fun w hw => ((hG w (Or.inl hw)).2).symm)
  have hpD : points (win D) = D := hD.interior_eq
  have h6 : ReadsIn p.q v E' (reouter N A) G χ α (tail (opn p.ρ r E' (b x) τ) (b x) τ ((b x).exitTime V))
      (l.field (win D) p (h x)) :=
    ReadsIn.congr hA (eqOn_refl _ _) (fun w hw => (hG w (Or.inl hw)).2)
      ((phys_diff hK hoz).comp hI.holo fun w hw => (hGH hw).1)
      (fun a ha b hb hab => hI.bij.injOn ha hb (phys_injOn hK hoz (hGH ha).1 (hGH hb).1 hab))
      (fun w hw => by rw [hpD]; exact (hGH hw).2) (lift_congr hα fun w hw => ((hG w (Or.inl hw)).2).symm) hα h5
  obtain ⟨τ', h7, h8⟩ := rides_tail (N := reouter N A) hg le_rfl hlt hr hA hv hI hG h6
  exact ⟨τ', h7, landRead_reouter h8⟩

end IGBlueprint.Lib.N40_3Fin
