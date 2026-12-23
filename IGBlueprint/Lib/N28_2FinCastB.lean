import IGBlueprint.Lib.N28_2FinCast

/-!
# Node 28.2: ordinary representatives almost surely (`Cast.rep`)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N28_2Fin.Cast

open IGBlueprint N25_6Fin

variable {Ω S W : Type} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace W]
  {J : Measure W} {P : Measure Ω} {Λ : Measure S} {X : W → Ω} {Y : W → S} {k : ℝ}
  {b : Background} {p : Seed} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → Ray} {O : Window} {l : Sheet}
  {V : Window} {z : ℕ → ℂ} {φ : ℝ} {g : S → Fld V} {δ : S → ℕ → Ray}

theorem recruit (hCo : ConicalHelpers k) (hρ : p.ρ < avoid k) (hlz : l.z = 0) (hz : denseList V z)
    (C : Cast J P Λ X Y k b p θ h γ O l V z φ g δ) (m : ℤ)
    (hφ : -θ * p.σ - m * p.r = -φ * chi k) :
    ∀ᵐ w ∂J, ∀ r T, (Passage.fromRay b.U l.z (γ (X w)) p θ m).freshInterval r T →
      (Passage.fromRay b.U l.z (γ (X w)) p θ m).pos '' Icc r T ⊆ points O →
      l.marked b.U (γ (X w)) r m →
      ∀ N ∈ 𝓝 ((Passage.fromRay b.U l.z (γ (X w)) p θ m).pos r), ∃ i, ∃ s ∈ Ioo r T,
        ∃ t ∈ (Passage.ray V (z i) (δ (Y w) i) k φ).I,
          (Passage.ray V (z i) (δ (Y w) i) k φ).fresh t ∧
          (Passage.ray V (z i) (δ (Y w) i) k φ).earlier t ⊆ N ∧
          (Passage.ray V (z i) (δ (Y w) i) k φ).earlier t ∩
            (Passage.fromRay b.U l.z (γ (X w)) p θ m).pos '' Icc r T ⊆
              {(Passage.fromRay b.U l.z (γ (X w)) p θ m).pos s} ∧
          (Passage.fromRay b.U l.z (γ (X w)) p θ m).matchedOut
            (Passage.ray V (z i) (δ (Y w) i) k φ) k s t := by
  exact C.of_joint (hCo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (C.joint hρ hlz hz) m hφ)

/-- **Ordinary representatives almost surely.** -/
theorem rep (h22 : Frozen22_1) (h23 : Frozen23_1) (h275 : Frozen27_5) (hPe : Persistence k)
    (hCo : ConicalHelpers k) (hρ : p.ρ < avoid k) (hlz : l.z = 0) (hz : denseList V z)
    (C : Cast J P Λ X Y k b p θ h γ O l V z φ g δ) (m : ℤ)
    (hφ : -θ * p.σ - m * p.r = -φ * chi k) :
    ∀ᵐ w ∂J, ∀ s ∈ Alive (around b.U l.z) (γ (X w)), l.marked b.U (γ (X w)) s m →
      ∀ O' : Set ℂ, IsOpen O' → O' ⊆ points O →
        (Passage.fromRay b.U l.z (γ (X w)) p θ m).pos s ∈ O' →
        Followed (Passage.fromRay b.U l.z (γ (X w)) p θ m)
          (fun i => Passage.ray V (z i) (δ (Y w) i) k φ) k s O' := by
  have h1 := C.fine_left h22 h23 C.fam.1.2
  have h2 := C.fine_right h22 h23
  have h3 := C.recruit hCo hρ hlz hz m hφ
  have key : ∀ (i : ℕ) (q : ℚ × ℚ) (ρ : ℚ) (N : ℤ), 0 < (ρ : ℝ) →
      Metric.ball (ratC q) ρ ⊆ points O → z i ∉ Metric.ball (ratC q) ρ →
      ∀ᵐ w ∂J, ∀ s t, (Passage.fromRay b.U l.z (γ (X w)) p θ m).localArc s →
        (Passage.ray V (z i) (δ (Y w) i) k φ).fresh t →
        (Passage.fromRay b.U l.z (γ (X w)) p θ m).pos s =
          (Passage.ray V (z i) (δ (Y w) i) k φ).pos t →
        (Passage.fromRay b.U l.z (γ (X w)) p θ m).pos s ∈ Metric.ball (ratC q) ρ →
        l.marked b.U (γ (X w)) s m → (discSheet (z i) (ratC q) N).marked V (δ (Y w) i) t 0 →
        (Passage.fromRay b.U l.z (γ (X w)) p θ m).matchedIn
          (Passage.ray V (z i) (δ (Y w) i) k φ) k s t →
        (Passage.fromRay b.U l.z (γ (X w)) p θ m).matchedOut
          (Passage.ray V (z i) (δ (Y w) i) k φ) k s t := by
    intro i q ρ N hρ0 hB hzB
    have hB' : ballWin (ratC q) ρ ≤ O := by
      show points (ballWin (ratC q) ρ) ⊆ points O
      rw [points_ball]; exact hB
    have hj := discSheet_over hρ0 hzB N
    have hT : Typical k (fun _ => univ) := fun g _ => ae_of_all _ fun _ => trivial
    have a1 := C.rule h275 hT hB' (j := discSheet (z i) (ratC q) N) rfl hj
    have a2 := C.persist hPe hρ hlz hz hB' (j := discSheet (z i) (ratC q) N) rfl hj
    filter_upwards [a1, a2] with w b1 b2 s t c1 c2 c3 c4 c5 c6 c7
    rw [← points_ball] at c4
    by_cases hf : (Passage.fromRay b.U l.z (γ (X w)) p θ m).fresh s
    · refine ((b1 m 0 s t ⟨hf, c2, c3⟩ c4 c5 c6).1 ?_).2
      obtain ⟨u, hu, v, hv, h5, h6, h7⟩ := c7
      exact ⟨u, hu, v, hv, h5, h6, h7.1⟩
    · exact b2 m 0 s t c1 hf c2 c3 c4 c5 c6 c7
  have key' : ∀ᵐ w ∂J, ∀ (i : ℕ) (q : ℚ × ℚ) (ρ : ℚ) (N : ℤ), 0 < (ρ : ℝ) →
      Metric.ball (ratC q) ρ ⊆ points O → z i ∉ Metric.ball (ratC q) ρ →
      ∀ s t, (Passage.fromRay b.U l.z (γ (X w)) p θ m).localArc s →
        (Passage.ray V (z i) (δ (Y w) i) k φ).fresh t →
        (Passage.fromRay b.U l.z (γ (X w)) p θ m).pos s =
          (Passage.ray V (z i) (δ (Y w) i) k φ).pos t →
        (Passage.fromRay b.U l.z (γ (X w)) p θ m).pos s ∈ Metric.ball (ratC q) ρ →
        l.marked b.U (γ (X w)) s m → (discSheet (z i) (ratC q) N).marked V (δ (Y w) i) t 0 →
        (Passage.fromRay b.U l.z (γ (X w)) p θ m).matchedIn
          (Passage.ray V (z i) (δ (Y w) i) k φ) k s t →
        (Passage.fromRay b.U l.z (γ (X w)) p θ m).matchedOut
          (Passage.ray V (z i) (δ (Y w) i) k φ) k s t := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun q => ae_all_iff.2 fun ρ => ae_all_iff.2 fun N => ?_
    by_cases hc : 0 < (ρ : ℝ) ∧ Metric.ball (ratC q) ρ ⊆ points O ∧ z i ∉ Metric.ball (ratC q) ρ
    · filter_upwards [key i q ρ N hc.1 hc.2.1 hc.2.2] with w hw _ _ _ using hw
    · exact ae_of_all _ fun w a1 a2 a3 => absurd ⟨a1, a2, a3⟩ hc
  filter_upwards [h1, h2, h3, key'] with w w1 w2 w3 w4 s hs hm O' hO' hO'O hsO
  refine rep_det w1 w2 C.sheet.2.2.2.2.2.2 C.le w3 ?_ hs hm hO' hO'O hsO
  intro i s t hsI hpos hsO hmk hf hin
  have htI : t ∈ Alive (around V (z i)) (δ (Y w) i) := hf.2.1.1
  have hne : (Passage.fromRay b.U l.z (γ (X w)) p θ m).pos s ≠ z i := by
    rw [hpos]
    show (Passage.fromRay V (z i) (δ (Y w) i) (.flow k 0 0) φ 0).pos t ≠ z i
    rw [(w2 i).pos_eq htI]
    intro h0
    exact (w2 i).ne_zero htI (by simpa using h0)
  obtain ⟨q, ρ, hρ0, hB, hzB, hx⟩ := exists_ratball O.isOpen hsO hne
  obtain ⟨N, hN⟩ := exists_marked hρ0 hzB (w2 i) htI (by
    rw [points_ball, (w2 i).atPoint_eq (p := .flow k 0 0) (θ := φ) (j := 0) htI]
    exact hpos ▸ hx) 0
  exact w4 i q ρ N hρ0 hB hzB s t ((w1.isPath).arc s hsI) hf hpos hx hmk hN hin

end IGBlueprint.Lib.N28_2Fin.Cast
