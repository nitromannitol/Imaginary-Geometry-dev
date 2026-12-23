import IGBlueprint.Lib.N53_1FinWChn

/-!
# Node 53.1, landing of the arms: a conic line and an ordinary ray

In the joint situation a conic line and an ordinary ray obey the exact rule 27.5 at each common visit which is fresh for the ordinary
ray. The visit need not be fresh for the conic line: below the threshold the line is replaced by an ordinary ray which follows it
(28.2, `below_rule`), above the threshold the line is simple (`above_rule`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N29_13Fin
open IGBlueprint.Lib.N25_6Fin (Alive)

variable {p : Seed} {S : ℝ → PlaneField → Ray} {Φ : WPField p.r → PlaneRay}

/-- The exact rule of the line `α`, `m` with the rays of the angle `φ` in the disc of the label. -/
def Lrl (p : Seed) (S : ℝ → PlaneField → Ray) (φ α : ℝ) (m : ℤ) (H : PlaneField) (L : Lab) (δ : ℕ → Ray) : Prop :=
  ∀ i s t, s ∈ (Passage.fromRay ⊤ 0 (S α H) p α m).I →
    (Passage.fromRay (wd L) (zs L i) (δ i) (.flow p.q 0 0) φ 0).fresh t →
    (Passage.fromRay ⊤ 0 (S α H) p α m).pos s = (Passage.fromRay (wd L) (zs L i) (δ i) (.flow p.q 0 0) φ 0).pos t →
    (Passage.fromRay ⊤ 0 (S α H) p α m).pos s ∈ points L.win → L.sh.marked ⊤ (S α H) s m →
      ∃ (O : Window) (T : Fld O), LocalRule p.q (fun _ => univ) T (Passage.fromRay ⊤ 0 (S α H) p α m)
        (Passage.fromRay (wd L) (zs L i) (δ i) (.flow p.q 0 0) φ 0) s t

variable {W : Type} [MeasurableSpace W] {J : Measure W} {X : W → PlaneField} {L : Lab} {φ : ℝ}

theorem above_rule (hp : p.good) (hk : flowing p.q) (hΦ : PlaneVersion p Φ) (hS : ∀ α, Smp p Φ α (S α))
    (hav : avoid p.q ≤ p.ρ) (hL : L.ok ⊤) {Y : W → Std (wd L)} (h : Over p S φ J X L Y) (α : ℝ) (m : ℤ) :
    ∀ᵐ e ∂J, Lrl p S φ α m (X e) L (raysOf (Y e)) := by
  obtain ⟨Λ, C₀, -⟩ := h
  have C := cast_sheet hp hS α hL C₀
  have := C.prob
  have a2 : ∀ᵐ e ∂J, ∀ (i : ℕ) (q : ℚ × ℚ) (ρ : ℚ) (N : ℤ), 0 < (ρ : ℝ) →
      ballWin (ratC q) ρ ≤ L.win → zs L i ∉ Metric.ball (ratC q) ρ → ∀ s t,
      (Passage.fromRay ⊤ 0 (S α (X e)) p α m).freshAt
        (Passage.fromRay (wd L) (zs L i) (raysOf (Y e) i) (.flow p.q 0 0) φ 0) s t →
      (Passage.fromRay ⊤ 0 (S α (X e)) p α m).pos s ∈ points (ballWin (ratC q) ρ) →
      L.sh.marked ⊤ (S α (X e)) s m → (discSheet (zs L i) (ratC q) N).marked (wd L) (raysOf (Y e) i) t 0 →
        ∃ (O : Window) (T : Fld O), LocalRule p.q (fun _ => univ) T
          (Passage.fromRay ⊤ 0 (S α (X e)) p α m)
          (Passage.fromRay (wd L) (zs L i) (raysOf (Y e) i) (.flow p.q 0 0) φ 0) s t := by
    simp only [ae_all_iff]
    intro i q ρ N h1 h2 h3
    have h4 := C.rule (@N27_5Closed.n27_5) (T := fun _ => univ) (fun _ _ => ae_of_all _ fun _ => trivial) h2
      (j := discSheet (zs L i) (ratC q) N) (i := i) rfl (discSheet_over h1 h3 N)
    filter_upwards [h4] with e he s t c1 c2 c3 c4
    exact ⟨_, _, he m 0 s t c1 c2 c3 c4⟩
  have a3 : ∀ᵐ e ∂J, ∀ s ∈ (Passage.fromRay ⊤ 0 (S α (X e)) p α m).I, (Passage.fromRay ⊤ 0 (S α (X e)) p α m).fresh s := by
    refine ae_of_ae_map (p := fun H => ∀ s ∈ (Passage.fromRay ⊤ 0 (S α H) p α m).I, (Passage.fromRay ⊤ 0 (S α H) p α m).fresh s)
      C.mX.aemeasurable ?_
    rw [C.lX]
    filter_upwards [(hS α).seq, ae_con hp hk.2 hΦ α, ae_con_inj hp hk.2 hΦ hav α] with H ⟨i, hi⟩ hn hinj s _
    rw [hi]
    refine hn.fresh_iff.2 (fr_of_ridge (hn.ridge 0) (hn.ne_seed s) fun r hr h => hr.ne (hinj ?_))
    simpa [pos] using h
  filter_upwards [a2, a3, C.fine_right N22_1Fin.n22_1_of N23_1Fin.n23_1] with e d3 d4 d2 i s t hs hf hpe hx hm
  have htI := hf.2.1.1
  have hx' : (Passage.fromRay (wd L) (zs L i) (raysOf (Y e) i) (.flow p.q 0 0) φ 0).pos t ∈ points L.win := hpe ▸ hx
  have hne := (d2 i).ray_ne htI p.q φ
  obtain ⟨q, ρ, hρ1, hq1, hq2, hq3⟩ := exists_ratball L.win.isOpen hx' hne
  have hmem : (Passage.fromRay (wd L) (zs L i) (raysOf (Y e) i) (.flow p.q 0 0) φ 0).pos t ∈
      points (ballWin (ratC q) ρ) := by rw [points_ball]; exact hq3
  obtain ⟨N, hN⟩ := exists_marked hρ1 hq2 (d2 i) htI (by
    rw [(d2 i).ray_atPoint htI p.q φ]; exact hmem) 0
  refine d3 i q ρ N hρ1 (fun v hv => hq1 ?_) hq2 s t ⟨d4 s hs, hf, hpe⟩ (by rw [hpe]; exact hmem) hm hN
  have hv' : v ∈ points (ballWin (ratC q) ρ) := hv
  rwa [points_ball] at hv'

/-- The rule for a passage which is followed by one ray of a list. -/
theorem rule_of_followed {k : ℝ} {a c : Passage} {c₀ : ℕ → Passage} (pa : IsPath a) (pc : IsPath c)
    (p₀ : ∀ i, IsPath (c₀ i)) (hk : chi k ≠ 0) (o₀ : ∀ i, a.offset = (c₀ i).offset) {O' : Set ℂ} {s t : ℝ}
    (hs : Followed a c₀ k s O') (hf : c.fresh t) (hsO : a.pos s ∈ O') (hst : a.pos s = c.pos t)
    (rule : ∀ i₀ s', (c₀ i₀).freshAt c s' t → (c₀ i₀).pos s' ∈ O' →
      ∃ (O : Window) (T : Fld O), LocalRule k (fun _ => univ) T (c₀ i₀) c s' t) :
    ∃ (O : Window) (T : Fld O), LocalRule k (fun _ => univ) T a c s t := by
  obtain ⟨i₀, r, u, τ, h1, h2, h3, h4, h5, -⟩ := hs
  have hsm : s ∈ Icc r u := ⟨h1.le, h2.le⟩
  have w₀ := Twin.ofInterior hk h4 (o₀ i₀) ⟨h1, h2⟩ pa (p₀ i₀) h3 (fun y hy => h5.2.1 (h4.maps hy))
  obtain ⟨O, T, hl⟩ := rule i₀ (τ s) ⟨h5.2.2 _ (h4.maps hsm), hf, by rw [h4.pos s hsm, hst]⟩
    (by rw [h4.pos s hsm]; exact hsO)
  obtain ⟨d, hd, hI, -⟩ := hf.1
  have tr : Track c c k (t - d) (t + d) id := ⟨continuousOn_id, strictMonoOn_id, fun _ _ => rfl,
    fun x _ => Eventually.of_forall fun z _ _ _ => rfl⟩
  have w₁ := Twin.ofInterior hk tr rfl ⟨by linarith, by linarith⟩ pc pc hI (fun y hy => hI hy) (x := t)
  exact ⟨O, T, localRule_tr w₀.symm w₁ (fun C hC => ⟨hC, rfl⟩) hl⟩

theorem below_rule (hp : p.good) (hk : flowing p.q) (hS : ∀ α, Smp p Φ α (S α))
    (hav : p.ρ < avoid p.q) (hL : L.ok ⊤) {Y Y' : W → Std (wd L)} {α β : ℝ} {m : ℤ} (hβ : β = α + m * p.r / p.σ)
    (h : Over p S φ J X L Y) (h' : Over p S β J X L Y') :
    ∀ᵐ e ∂J, Lrl p S φ α m (X e) L (raysOf (Y e)) := by
  subst hβ
  obtain ⟨Λ, C, -⟩ := h
  obtain ⟨Λ', C₀', -⟩ := h'
  have C' := cast_sheet hp hS α hL C₀'
  have := C.prob
  have h22 := N22_1Fin.n22_1_of
  have h23 := N23_1Fin.n23_1
  have hσ := N28_2Fin.σ_ne hp hk.2
  have r₀ := C'.rep h22 h23 (@N27_5Closed.n27_5) (persist_all hk) (N27_5Cnl.conicalHelpers hk) hav rfl (zs_dense hL) m (period_ratio hσ α m)
  have key : ∀ᵐ w ∂J, ∀ (i₀ i₁ : ℕ) (q' : ℚ × ℚ) (ρ' : ℚ) (N₀ N₁ : ℤ), 0 < (ρ' : ℝ) →
      Metric.ball (ratC q') ρ' ⊆ points L.win → zs L i₀ ∉ Metric.ball (ratC q') ρ' →
      zs L i₁ ∉ Metric.ball (ratC q') ρ' →
      restrictField (ballWin (ratC q') ρ') (Y' w).1 = restrictField (ballWin (ratC q') ρ') (Y w).1 →
      ∀ s t : ℝ, (Passage.ray (wd L) (zs L i₀) (raysOf (Y' w) i₀) p.q (α + m * p.r / p.σ)).freshAt
          (Passage.ray (wd L) (zs L i₁) (raysOf (Y w) i₁) p.q φ) s t →
        (Passage.ray (wd L) (zs L i₀) (raysOf (Y' w) i₀) p.q (α + m * p.r / p.σ)).pos s ∈
          points (ballWin (ratC q') ρ') →
        (discSheet (zs L i₀) (ratC q') N₀).marked (wd L) (raysOf (Y' w) i₀) s 0 →
        (discSheet (zs L i₁) (ratC q') N₁).marked (wd L) (raysOf (Y w) i₁) t 0 →
          LocalRule p.q (fun _ => univ) (restrictField (ballWin (ratC q') ρ') (Y' w).1)
            (Passage.ray (wd L) (zs L i₀) (raysOf (Y' w) i₀) p.q (α + m * p.r / p.σ))
            (Passage.ray (wd L) (zs L i₁) (raysOf (Y w) i₁) p.q φ) s t := by
    simp only [ae_all_iff]
    intro i₀ i₁ q' ρ' N₀ N₁ c1 c2 c3 c4
    have hB : ballWin (ratC q') ρ' ≤ wd L := by
      refine le_trans ?_ (win_le hL)
      show points (ballWin (ratC q') ρ') ⊆ points L.win
      rw [points_ball]; exact c2
    exact helpers_rule (@N27_5Closed.n27_5) C'.mY C.mY C'.lY C.lY C'.fam C.fam (T := fun _ => univ)
      (fun _ _ => ae_of_all _ fun _ => trivial) hB (i₀ := i₀)
      (i₁ := i₁) (j₀ := discSheet (zs L i₀) (ratC q') N₀) (j₁ := discSheet (zs L i₁) (ratC q') N₁) rfl rfl
      (discSheet_over c1 c3 N₀) (discSheet_over c1 c4 N₁)
  filter_upwards [r₀, key, C.field, C'.field, C'.fine_left h22 h23 hk.2, C'.fine_right h22 h23, C.fine_right h22 h23]
    with e b1 b3 b5 b4 b6 b8 b9 i₁ s t hs hf hst hsO hms
  have b6' : Fine (around ⊤ 0) (S α (X e)) := b6
  refine rule_of_followed (O' := points L.win) (c₀ := fun i => Passage.ray (wd L) (zs L i) (raysOf (Y' e) i) p.q (α + m * p.r / p.σ))
    b6'.isPath (b9 i₁).isPath (fun i => (b8 i).isPath) hσ (fun i => ?_)
    (b1 s hs hms _ L.win.isOpen Subset.rfl hsO) hf hsO hst ?_
  · show -α * p.σ - m * p.r = -(α + m * p.r / p.σ) * p.σ - ((0 : ℤ) : ℝ) * _
    rw [period_ratio hσ]; push_cast; ring
  · intro i₀ s' hfr hpos
    have hs1 : s' ∈ Alive (around (wd L) (zs L i₀)) (raysOf (Y' e) i₀) := hfr.1.2.1.1
    have ht1 : t ∈ Alive (around (wd L) (zs L i₁)) (raysOf (Y e) i₁) := hf.2.1.1
    have n₀ : (Passage.ray (wd L) (zs L i₀) (raysOf (Y' e) i₀) p.q (α + m * p.r / p.σ)).pos s' ≠ zs L i₀ :=
      Fine.ray_ne (b8 i₀) hs1 _ _
    have n₁ : (Passage.ray (wd L) (zs L i₀) (raysOf (Y' e) i₀) p.q (α + m * p.r / p.σ)).pos s' ≠ zs L i₁ := by
      have h1 := Fine.ray_ne (b9 i₁) ht1 p.q φ
      have h2 : (Passage.ray (wd L) (zs L i₀) (raysOf (Y' e) i₀) p.q (α + m * p.r / p.σ)).pos s' =
        (Passage.ray (wd L) (zs L i₁) (raysOf (Y e) i₁) p.q φ).pos t := hfr.2.2
      exact fun h0 => h1 (h2.symm.trans h0)
    obtain ⟨q', ρ', d1, d2, d3, d4⟩ := exists_ratball (L.win.isOpen.inter isOpen_compl_singleton)
      (⟨hpos, n₁⟩ : _ ∈ points L.win ∩ {zs L i₁}ᶜ) n₀
    obtain ⟨N₀, hN₀⟩ := exists_marked d1 d3 (b8 i₀) hs1 (by
      rw [points_ball]
      exact (Fine.ray_atPoint (b8 i₀) hs1 p.q (α + m * p.r / p.σ)).symm ▸ d4) 0
    have d5 : zs L i₁ ∉ Metric.ball (ratC q') ρ' := fun h0 => (d2 h0).2 rfl
    obtain ⟨N₁, hN₁⟩ := exists_marked d1 d5 (b9 i₁) ht1 (by
      rw [points_ball]
      exact (Fine.ray_atPoint (b9 i₁) ht1 p.q φ).symm ▸ hfr.2.2 ▸ d4) 0
    have hB : ballWin (ratC q') ρ' ≤ L.win := by
      show points (ballWin (ratC q') ρ') ⊆ points L.win
      rw [points_ball]; exact fun w hw => (d2 hw).1
    have e₀ : restrictField (ballWin (ratC q') ρ') (Y' e).1 = restrictField (ballWin (ratC q') ρ') (Y e).1 := by
      rw [← restrict_restrict hB (win_le hL), ← restrict_restrict hB (win_le hL), b4, b5]
    exact ⟨_, _, b3 i₀ i₁ q' ρ' N₀ N₁ d1 (fun w hw => (d2 hw).1) d3 d5 e₀ s' t hfr
      (by rw [points_ball]; exact d4) hN₀ hN₁⟩

end IGBlueprint.Lib.N53_1Fin
