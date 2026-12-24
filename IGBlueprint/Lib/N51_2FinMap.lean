import IGBlueprint.Lib.N51_2FinChl

/-!
# Node 51.2: cuts and one-to-one maps

The cut of the image of a curve is the image of the cut (`cut_map`), and the exit events correspond (`exitIn_map`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N51_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_4Fin
open IGBlueprint.Lib.N17_3Fin (Clocked clocked_fun)

local notation "I" => unitInterval

theorem hits_iff {E : Set Sph} {c : Curve} : c ∈ (setStop E).hits ↔ ∃ t ∈ I, c.run t ∈ E := by
  constructor
  · rintro ⟨t, h⟩
    exact ⟨t, t.2, by rw [N17_2Chart.run_coe]; exact h⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨⟨t, ht⟩, by rw [← N17_2Chart.run_coe]; exact h⟩

theorem ft_eq {E : Set Sph} {c : Curve} {t : ℝ} (ht : t ∈ I) (h : c.run t ∈ E) (h' : ∀ s ∈ I, c.run s ∈ E → t ≤ s) : c.firstTime E = t := by
  refine le_antisymm (ft_le' ht h) (le_csInf (insert_nonempty _ _) ?_)
  rintro x (rfl | hx)
  · exact ht.2
  · exact h' x hx.1 hx.2

section Map
variable {F : SphereMap} (hF : Continuous F) {c : Curve} {E : Set Sph}
include hF

theorem map_clock (c : Curve) : ∃ φ, Clocked (c.map F) (F ∘ c.run) φ :=
  clocked_fun (hF.comp (N17_2Window.continuous_run c)).continuousOn

theorem hits_map : c.map F ∈ (setStop E).hits ↔ c ∈ (setStop (F ⁻¹' E)).hits := by
  obtain ⟨φ, h⟩ := map_clock hF c
  rw [hits_iff, hits_iff]
  constructor
  · rintro ⟨t, ht, h1⟩
    obtain ⟨s, hs, rfl⟩ := h.surj ht
    exact ⟨s, hs, by rw [h.run s hs] at h1; exact h1⟩
  · rintro ⟨s, hs, h1⟩
    exact ⟨φ s, h.maps hs, by rw [h.run s hs]; exact h1⟩

theorem ft_clock (hE : IsClosed E) (hc : c ∈ (setStop (F ⁻¹' E)).hits) {φ : ℝ → ℝ} (h : Clocked (c.map F) (F ∘ c.run) φ) :
    (c.map F).firstTime E = φ (c.firstTime (F ⁻¹' E)) := by
  have h1 := ft_mem (F ⁻¹' E) c
  have h2 : F (c.run (c.firstTime (F ⁻¹' E))) ∈ E := run_ft (hE.preimage hF) (hits_iff.1 hc)
  refine ft_eq (h.maps h1) (by rw [h.run _ h1]; exact h2) fun s hs h3 => ?_
  obtain ⟨u, hu, rfl⟩ := h.surj hs
  rw [h.run u hu] at h3
  exact h.mono h1 hu (ft_le' hu h3)

theorem cut_map (hE : IsClosed E) (hc : c ∈ (setStop (F ⁻¹' E)).hits) :
    (setStop E).cut (c.map F) = ((setStop (F ⁻¹' E)).cut c).map F := by
  set σ := c.firstTime (F ⁻¹' E) with hσ
  have hσI := ft_mem (F ⁻¹' E) c
  have hσE : F (c.run σ) ∈ E := run_ft (hE.preimage hF) (hits_iff.1 hc)
  have hcut : (setStop (F ⁻¹' E)).cut c = c.part 0 σ := rfl
  rw [hcut]
  set A := c.part 0 σ with hA
  have hpre : (A.map F).Prefix (c.map F) := N51_1Fin.Tre.prefix_map ⟨σ, hσI, rfl⟩ hF
  have h1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hrun : ∀ u ∈ I, A.run u = c.run (σ * u) := fun u hu => N1_1.part_run c hσI hu
  have hE1 : F (A.run 1) ∈ E := by rw [hrun 1 h1, mul_one]; exact hσE
  obtain ⟨φ, h⟩ := map_clock hF A
  have hqh : A.map F ∈ (setStop E).hits := hits_iff.2 ⟨φ 1, h.maps h1, by rw [h.run 1 h1]; exact hE1⟩
  have hval := (setStop_valid hE).2.2 _ hqh
  rw [(hval.2 _ (StrongMarkov.prefix_trans hval.1 hpre)).2]
  -- the image of the cut visits `E` only at its end
  rcases hσI.1.eq_or_lt with h4 | h4
  · have hcc : ∀ s ∈ I, (A.map F).run s = F (c.run 0) := fun s hs => by
      obtain ⟨v, hv, rfl⟩ := h.surj hs
      rw [h.run v hv]
      show F (A.run v) = _
      rw [hrun v hv, hσ, ← h4, zero_mul]
    refine N51_1Fin.Tre.ext_run fun u hu => ?_
    have h5 := ft_mem E (A.map F)
    show ((A.map F).part 0 ((A.map F).firstTime E)).run u = _
    rw [N1_1.part_run _ h5 hu, hcc _ (unitInterval.mul_mem h5 hu), hcc _ hu]
  · have h6 : (A.map F).firstTime E = 1 := by
      have hφ1 : φ 1 = 1 := by
        obtain ⟨s, hs, e⟩ := h.surj h1
        have h7 := h.mono hs h1 hs.2
        rw [e] at h7
        exact le_antisymm (h.maps h1).2 h7
      refine ft_eq h1 (by rw [← hφ1, h.run 1 h1]; exact hE1) fun s hs h2 => ?_
      obtain ⟨u, hu, rfl⟩ := h.surj hs
      rw [h.run u hu] at h2
      have h2 : F (A.run u) ∈ E := h2
      rw [hrun u hu] at h2
      have h3 : σ ≤ σ * u := ft_le' (unitInterval.mul_mem hσI hu) h2
      have h5 : u = 1 := by
        refine le_antisymm hu.2 ?_
        by_contra h6
        have := mul_lt_mul_of_pos_left (not_le.1 h6) h4
        rw [mul_one] at this
        exact absurd h3 (not_le.2 this)
      rw [h5, hφ1]
    show (A.map F).part 0 ((A.map F).firstTime E) = _
    rw [h6, N1_1.part_zero_one]

theorem cutIn_map (hE : IsClosed E) (A : Set Curve) :
    c.map F ∈ cutIn E A ↔ c ∈ cutIn (F ⁻¹' E) ((fun q => q.map F) ⁻¹' A) := by
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := (hits_map hF).1 h1
    exact ⟨h3, by rw [cut_map hF hE h3] at h2; exact h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(hits_map hF).2 h1, by rw [cut_map hF hE h1]; exact h2⟩

theorem exitIn_map (hE : IsClosed E) (A : Set Curve) (P : Set Sph) (h : c.map F ∈ exitIn E A P) :
    c ∈ exitIn (F ⁻¹' E) ((fun q => q.map F) ⁻¹' A) (F ⁻¹' P) := by
  obtain ⟨h1, t, ht, h2⟩ := h
  have h3 := (cutIn_map hF hE A).1 h1
  refine ⟨h3, ?_⟩
  obtain ⟨φ, hφ⟩ := map_clock hF c
  have e := ft_clock hF hE h3.1 hφ
  have hσ := ft_mem (F ⁻¹' E) c
  have htI : t ∈ I := ⟨(ft_mem E _).1.trans ht.1, ht.2⟩
  obtain ⟨u, hu, rfl⟩ := hφ.surj htI
  rw [e] at ht
  rcases le_total (c.firstTime (F ⁻¹' E)) u with h4 | h4
  · exact ⟨u, ⟨h4, hu.2⟩, by rw [hφ.run u hu] at h2; exact h2⟩
  · have h5 : φ u = φ (c.firstTime (F ⁻¹' E)) := le_antisymm (hφ.mono hu hσ h4) ht.1
    exact ⟨_, ⟨le_rfl, hσ.2⟩, by rw [h5, hφ.run _ hσ] at h2; exact h2⟩

end Map

end IGBlueprint.Lib.N51_2Fin
