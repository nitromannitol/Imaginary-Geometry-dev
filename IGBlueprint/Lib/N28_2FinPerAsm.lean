import IGBlueprint.Lib.N28_2FinPerScene
import IGBlueprint.Lib.N28_2P4
import IGBlueprint.Lib.N28_2FinCastB
import IGBlueprint.Lib.N27_5CnlAll
import IGBlueprint.Lib.N29_1Fresh

/-!
# Node 28.2, persistence: the assembly

`persistence_of`: `Persistence k` from the landing of ordinary rays (`OrdLand`), the pieces P3, P5, P10, the induction in
one scene (`ScenePersists`, piece P8b) and the second family (`Doubles`, piece P8f).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N28_2FinPer

open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N27_5Fin (regions)

/-- Piece P8b, `N28_2P8.persist_scene`. -/
def ScenePersists (k : ℝ) : Prop :=
  ∀ {𝒩 : Set Nest}, (∀ N ∈ 𝒩, N.valid) → NestLand 𝒩 →
    ∀ {U V O : Window} {l : Sheet} {p : Seed} {θ : ℝ} {γ : Ray} {h : Fld O} {g : Fld V} {z : ℕ → ℂ} {φ : ℤ → ℝ}
    {ε : ℤ → ℕ → Ray}, l.z = 0 → Scene 𝒩 k U V O l p θ γ h g z φ ε → ∀ {c : Passage}, IsPath c →
    (∀ q : ℤ × ℕ, PairLand 𝒩 k g (Passage.ray V (z q.2) (ε q.1 q.2) k (φ q.1)) c) →
    ∀ {z₁ : ℂ}, Seeded c z₁ → ∀ (m : ℤ) {s v : ℝ}, s ∈ (Passage.fromRay U l.z γ p θ m).I →
    ¬ (Passage.fromRay U l.z γ p θ m).fresh s → c.fresh v →
    (Passage.fromRay U l.z γ p θ m).pos s = c.pos v → c.pos v ∈ points O →
    (Passage.fromRay U l.z γ p θ m).matchedIn c k s v → (Passage.fromRay U l.z γ p θ m).matchedOut c k s v

/-- Piece P8f, `N28_2P8.exists_double`. -/
def Doubles (k : ℝ) : Prop :=
  ∀ {Ω S : Type} [MeasurableSpace Ω]
    [MeasurableSpace S] {Q : Measure (Ω × S)} {P : Measure Ω} {Λ : Measure S} {b : Background} {p : Seed} {θ : ℝ}
    {h : Ω → Fld b.U} {γ : Ω → Ray} {O : Window} {l : Sheet} {V : Window} {z : ℕ → ℂ} {ψ : ℝ} {g : S → Fld V}
    {δ : S → ℕ → Ray}, JointLaw Q P Λ k b p θ h γ O l V z ψ g δ → ∀ φ : ℤ → ℝ,
    ∃ (X : Type) (_ : MeasurableSpace X) (Q' : Measure (Ω × (S × X))) (Λ' : Measure (S × X)) (ε : X → ℤ → ℕ → Ray),
      Q'.map (fun e => (e.1, e.2.1)) = Q ∧ (∀ q : Ω × S → Prop, (∀ᵐ e ∂Q', q (e.1, e.2.1)) → ∀ᵐ e ∂Q, q e) ∧
      (∀ m, JointLaw Q' P Λ' k b p θ h γ O l V z (φ m) (fun e => g e.1) fun e => ε e.2 m) ∧
      (∀ q q' : ℤ × ℕ, q ≠ q' → OrdinaryFamily (.proper V 0) k Λ' ![z q.2, z q'.2] ![φ q.1, φ q'.1] (fun e => g e.1)
        fun e => ![ε e.2 q.1 q.2, ε e.2 q'.1 q'.2]) ∧
      ∀ (q : ℤ × ℕ) (i : ℕ), OrdinaryFamily (.proper V 0) k Λ' ![z q.2, z i] ![φ q.1, ψ] (fun e => g e.1)
        fun e => ![ε e.2 q.1 q.2, δ e.1 i]

/-- The joint law as a joint situation. -/
theorem cast_of_joint {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {Q : Measure (Ω × S)} {P : Measure Ω}
    {Λ : Measure S} {k : ℝ} {b : Background} {p : Seed} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → Ray} {O : Window} {l : Sheet}
    {V : Window} {z : ℕ → ℂ} {ψ : ℝ} {g : S → Fld V} {δ : S → ℕ → Ray} (hJ : JointLaw Q P Λ k b p θ h γ O l V z ψ g δ) :
    Cast Q P Λ Prod.fst Prod.snd k b p θ h γ O l V z ψ g δ := by
  have hP := hJ.prob
  have hΛ : IsProbabilityMeasure Λ := hJ.fam.2.2.1
  obtain ⟨κ, hκ, F, hF, h1, h2, h3⟩ := hJ.law
  have hR : Measurable fun e => restrictField O (g e) := (N37_3.measurable_restrictField hJ.le).comp hJ.mg
  have hac : P.map F ≪ Λ.map fun e => restrictField O (g e) := by
    rw [← Measure.map_congr h2]; exact hJ.dom
  subst h3
  refine ⟨inferInstance, measurable_fst, measurable_snd, Measure.fst_compProd _ _, ?_, hJ.sheet, hJ.fam, hJ.mg, hJ.mδ, ?_,
    hJ.le, hJ.dom, κ, hκ, F, hF, h1, h2, by simp⟩
  · refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    rw [Measure.map_apply measurable_snd hs]
    exact measure_eq_zero_iff_ae_notMem.2
      (N27_5Cnl.ae_snd hF hR hac h1 (q := fun e => e ∉ s) (measure_eq_zero_iff_ae_notMem.1 h0))
  · filter_upwards [N27_5Cnl.ae_same hF hR hac h1, N27_5Cnl.ae_fst (κ := κ) hF h2] with y y1 y2
    exact y1.trans y2.symm

/-- The statement for a pair only sees the positions. -/
theorem PairLand.congr {𝒩 : Set Nest} {k : ℝ} {V : Window} {g : Fld V} {a c c' : Passage} (hI : c'.I = c.I)
    (hp : c'.pos = c.pos) (h : PairLand 𝒩 k g a c) : PairLand 𝒩 k g a c' := by
  obtain ⟨I, q, r, o⟩ := c
  obtain ⟨I', q', r', o'⟩ := c'
  dsimp only at hI hp
  subst hI hp
  intro D₀ h1 h2 h3 s₀ s₁ t₀ t₁ hF
  exact h D₀ h1 h2 h3 s₀ s₁ t₀ t₁ ⟨hF.lt, hF.lt', hF.mem, hF.mem', hF.inj, hF.inj', hF.sub, hF.sub', hF.off, hF.off',
    hF.cross, hF.cross', hF.reach, hF.reach', hF.meet⟩

theorem fromRay_pos (V : Window) (z : ℂ) (γ : Ray) (p : Seed) (θ : ℝ) (n : ℤ) :
    (Passage.fromRay V z γ p θ n).pos = (Passage.fromRay V z γ p θ 0).pos := by
  funext t
  show Complex.exp (deck n _) + z = Complex.exp (deck 0 _) + z
  rw [N29_1.exp_deck, N29_1.exp_deck]

theorem dom_of_fits {k : ℝ} {V : Window} (h : (Background.proper V 0).fits (.flow k 0 0)) : N27_3K1.Dom V 0 := by
  obtain ⟨hv, hc, -⟩ := h
  rcases hv with ⟨h1, h2, h3, -⟩ | ⟨-, -, h⟩
  · exact ⟨h1, hc, h2, h3⟩
  · cases h

/-- The rule at fresh visits, for the conical ray and the family: a common incoming arc goes on. -/
theorem ae_fresh {k : ℝ} {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {Q : Measure (Ω × S)}
    {P : Measure Ω} {Λ : Measure S} {b : Background} {p : Seed} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → Ray} {O : Window}
    {l : Sheet} {V : Window} {z : ℕ → ℂ} {ψ : ℝ} {g : S → Fld V} {δ : S → ℕ → Ray}
    (C : Cast Q P Λ Prod.fst Prod.snd k b p θ h γ O l V z ψ g δ) :
    ∀ᵐ w ∂Q, ∀ (m : ℤ) (i : ℕ) (s t : ℝ), let a := Passage.fromRay b.U l.z (γ w.1) p θ m
      let c := Passage.ray V (z i) (δ w.2 i) k ψ
      a.freshAt c s t → a.pos s ∈ points O → l.marked b.U (γ w.1) s m → a.matchedIn c k s t → a.matchedOut c k s t := by
  have h2 := C.fine_right (@N22_1Fin.n22_1_of) (@N23_1Fin.n23_1)
  have key : ∀ᵐ w ∂Q, ∀ (i : ℕ) (q : ℚ × ℚ) (ρ : ℚ) (N : ℤ), 0 < (ρ : ℝ) →
      Metric.ball (ratC q) ρ ⊆ points O → z i ∉ Metric.ball (ratC q) ρ →
      ∀ (m : ℤ) (s t : ℝ), let a := Passage.fromRay b.U l.z (γ w.1) p θ m
        let c := Passage.ray V (z i) (δ w.2 i) k ψ
        a.freshAt c s t → a.pos s ∈ Metric.ball (ratC q) ρ → l.marked b.U (γ w.1) s m →
        (discSheet (z i) (ratC q) N).marked V (δ w.2 i) t 0 → a.matchedIn c k s t → a.matchedOut c k s t := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun q => ae_all_iff.2 fun ρ => ae_all_iff.2 fun N => ?_
    by_cases hc : 0 < (ρ : ℝ) ∧ Metric.ball (ratC q) ρ ⊆ points O ∧ z i ∉ Metric.ball (ratC q) ρ
    · have hB' : ballWin (ratC q) ρ ≤ O := by
        show points (ballWin (ratC q) ρ) ⊆ points O
        rw [points_ball]; exact hc.2.1
      have hT : Typical k (fun _ => univ) := fun g _ => ae_of_all _ fun _ => trivial
      filter_upwards [C.rule @N27_5Closed.n27_5 hT hB' (j := discSheet (z i) (ratC q) N) rfl
        (discSheet_over hc.1 hc.2.2 N)] with w b1 _ _ _ m s t A c c1 c4 c5 c6 c7
      rw [← points_ball] at c4
      refine ((b1 m 0 s t c1 c4 c5 c6).1 ?_).2
      obtain ⟨u, hu, v, hv, h5, h6, h7⟩ := c7
      exact ⟨u, hu, v, hv, h5, h6, h7.1⟩
    · exact ae_of_all _ fun w a1 a2 a3 => absurd ⟨a1, a2, a3⟩ hc
  filter_upwards [h2, key] with w w2 w4 m i s t A c hfr hsO hmk hin
  have htI : t ∈ N25_6Fin.Alive (around V (z i)) (δ w.2 i) := hfr.2.1.2.1.1
  have hne : (Passage.fromRay b.U l.z (γ w.1) p θ m).pos s ≠ z i := by
    rw [hfr.2.2]
    show (Passage.fromRay V (z i) (δ w.2 i) (.flow k 0 0) ψ 0).pos t ≠ z i
    rw [(w2 i).pos_eq htI]
    intro h0
    exact (w2 i).ne_zero htI (by simpa using h0)
  obtain ⟨q, ρ, hρ0, hB, hzB, hx⟩ := exists_ratball O.isOpen hsO hne
  obtain ⟨N, hN⟩ := exists_marked hρ0 hzB (w2 i) htI (by
    rw [points_ball, (w2 i).atPoint_eq (p := .flow k 0 0) (θ := ψ) (j := 0) htI]
    exact hfr.2.2 ▸ hx) 0
  exact w4 i q ρ N hρ0 hB hzB m s t hfr hx hmk hN hin

/-- **The assembly.** -/
theorem persistence_of {k : ℝ} (hk : flowing k) (h3 : ConeLand k) (h5 : Landings) (h10 : ConeRecurs k) (hO : OrdLand k)
    (hS : ScenePersists k) (hD : Doubles k) : Persistence k := by
  intro Ω S _ _ Q P Λ b p θ h γ O l V z ψ g δ hJ B j i hB hjz hj
  have hP := hJ.prob
  obtain ⟨𝒩, hc, hv, hN⟩ := h5
  have hχ : 0 < chi k := N27_3K7.chi_pos hk
  set φ : ℤ → ℝ := fun m => (θ * p.σ + m * p.r) / chi k with hφ
  have hang : ∀ m : ℤ, -θ * p.σ - m * p.r = -φ m * chi k := fun m => by
    simp only [hφ]; field_simp; ring
  obtain ⟨X, _, Q', Λ', ε, hQ, hret, hJm, hpr, hpo⟩ := hD hJ φ
  refine hret (fun e => ∀ (m n : ℤ) (s t : ℝ), _) ?_
  have C := fun m => cast_of_joint (hJm m)
  have hDom : N27_3K1.Dom V 0 := dom_of_fits hJ.fam.2.1
  have hac : Q'.map Prod.snd ≪ Λ' := (C 0).lY
  have hsnd : ∀ {q : S × X → Prop}, (∀ᵐ e ∂Λ', q e) → ∀ᵐ w ∂Q', q w.2 := fun hq =>
    ae_of_ae_map measurable_snd.aemeasurable (hac.ae_le hq)
  have hfst : ∀ {q : Ω → Prop}, (∀ᵐ x ∂P, q x) → ∀ᵐ w ∂Q', q w.1 := fun hq => by
    rw [← (C 0).lX] at hq
    exact ae_of_ae_map measurable_fst.aemeasurable hq
  have h22 : N25_6Fin.Frozen22_1 := @N22_1Fin.n22_1_of
  have h23 : Frozen23_1 := @N23_1Fin.n23_1
  -- facts about the conical ray
  have a1 : ∀ᵐ x ∂P, ∀ D ∈ regions, Bornology.IsBounded D → closure D ⊆ points O → ∀ N ∈ 𝒩, ∀ (q : ℚ × ℚ) (e : Side),
      ∀ m : ℤ, let a := Passage.fromRay b.U l.z (γ x) p θ m
      ∀ τ, Returns a τ → ∀ (χ : ℂ → ℂ) (α : ℂ → ℝ), Lands D (a.earlier τ) (ratC q) N e a.pos τ χ → Lift H χ α →
        ∃ τ' ∈ a.I, LandRead k N e χ α (l.field O p (h x)) a.pos τ τ' := by
    refine (ae_ball_iff N27_5Fin.countable_regions).2 fun D hD => ?_
    by_cases hb : Bornology.IsBounded D ∧ closure D ⊆ points O
    · have h6 : ∀ᵐ x ∂P, ∀ N ∈ 𝒩, ∀ (q : ℚ × ℚ) (e : Side), ∀ m : ℤ, let a := Passage.fromRay b.U l.z (γ x) p θ m
          ∀ τ, Returns a τ → ∀ (χ : ℂ → ℂ) (α : ℂ → ℝ), Lands D (a.earlier τ) (ratC q) N e a.pos τ χ → Lift H χ α →
            ∃ τ' ∈ a.I, LandRead k N e χ α (l.field O p (h x)) a.pos τ τ' := by
        refine (ae_ball_iff hc).2 fun N hN' => ae_all_iff.2 fun q => ?_
        have h7 := fun e => h3 hJ.force hJ.root hJ.sheet (N27_5Fin.regions_open hD) hb.1 hb.2 (ratC q) (hv N hN') e
        filter_upwards [h7 .left, h7 .right] with x x1 x2 e
        cases e
        · exact x1
        · exact x2
      exact h6.mono fun x hx _ _ => hx
    · exact ae_of_all _ fun x h7 h8 => absurd ⟨h7, h8⟩ hb
  have a2 := h10 hJ.force hJ.root hJ.sheet
  have a3 := N28_2P4.ae_ladder hk hJ.force hJ.root hJ.sheet
  have a4 := (C 0).fine_left h22 h23 hk.2
  -- facts about the helpers
  have b1 : ∀ᵐ w ∂Q', ∀ (m : ℤ) (i : ℕ), Fine (around V (z i)) (ε w.2.2 m i) :=
    ae_all_iff.2 fun m => (C m).fine_right h22 h23
  have b2 : ∀ᵐ w ∂Q', ∀ m : ℤ, _ := ae_all_iff.2 fun m =>
    (C m).recruit (N27_5Cnl.conicalHelpers hk) hJ.force hJ.root hJ.dense m (hang m)
  have b3 : ∀ᵐ w ∂Q', ∀ m : ℤ, _ := ae_all_iff.2 fun m => ae_fresh (C m)
  have b4 : ∀ᵐ w ∂Q', ∀ q q' : ℤ × ℕ, q ≠ q' → PairLand 𝒩 k (g w.2.1)
      (Passage.ray V (z q.2) (ε w.2.2 q.1 q.2) k (φ q.1)) (Passage.ray V (z q'.2) (ε w.2.2 q'.1 q'.2) k (φ q'.1)) := by
    refine ae_all_iff.2 fun q => ae_all_iff.2 fun q' => ?_
    by_cases hq : q = q'
    · exact ae_of_all _ fun w hw => absurd hq hw
    · exact (hsnd (hO 𝒩 hc hv V 0 Λ' _ _ _ _ hDom (hpr q q' hq))).mono fun w hw _ => hw
  have b5 : ∀ᵐ w ∂Q', ∀ q : ℤ × ℕ, PairLand 𝒩 k (g w.2.1)
      (Passage.ray V (z q.2) (ε w.2.2 q.1 q.2) k (φ q.1)) (Passage.ray V (z i) (δ w.2.1 i) k ψ) :=
    ae_all_iff.2 fun q => hsnd (hO 𝒩 hc hv V 0 Λ' _ _ _ _ hDom (hpo q i))
  have b6 : ∀ᵐ w ∂Q', Fine (around V (z i)) (δ w.2.1 i) := by
    have h6 := (hpo (0, 0) i).2.2.2.2.1 1
    exact hsnd (ae_fine h22 h23 (N26_1Fin.flow_good k hk) hk.2 (hpo (0, 0) i).2.1 h6)
  filter_upwards [hfst a1, hfst a2, hfst a3, a4, b1, b2, b3, b4, b5, b6, (C 0).field] with w c1 c2 c3 c4 d1 d2 d3 d4 d5 d6 c5
  intro m n s t a c hloc hns hft hpos hsB hmk hmk' hin
  have hsc : Scene 𝒩 k b.U V O l p θ (γ w.1) (l.field O p (h w.1)) (g w.2.1) z φ (ε w.2.2) :=
    { le := hJ.le
      lies := hJ.sheet.2.2.2.2.2.2
      fine := c4
      fineε := d1
      angle := hang
      field := c5
      self := fun m D hD hb hcl N hN' q e τ hτ χ α hL hα => c1 D hD hb hcl N hN' q e m τ hτ χ α hL hα
      recurs := c2
      ladder := c3
      recruit := fun m => d2 m
      fresh := fun m i s t => d3 m m i s t
      pair := d4 }
  have hsO : c.pos t ∈ points O := hpos ▸ hB hsB
  refine hS hv hN hJ.root hsc (c := c) d6.isPath (fun q => PairLand.congr (c := Passage.ray V (z i) (δ w.2.1 i) k ψ) rfl
    (fromRay_pos _ _ _ _ _ _) (d5 q)) (z₁ := z i) ?_ m
    (N28_2Fin.localArc_mem hloc) hns hft hpos hsO hin
  exact fun r hr => d6.seed_mem hr

end IGBlueprint.Lib.N28_2FinPer
