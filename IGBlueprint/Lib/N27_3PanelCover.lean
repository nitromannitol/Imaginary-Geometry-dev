import IGBlueprint.Lib.N27_3PanelDefs
import IGBlueprint.Lib.N27_3RaySupport
import IGBlueprint.Lib.N27_3PanelRays
import IGBlueprint.Lib.N27_3PanelTracks
import IGBlueprint.Lib.N27_3PanelGates

/-! Node 27.3, assembly of the panel cover from the track turns, the field transfer
and the cap reading. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1.Q025 IGBlueprint.Lib.N27_1.Q025.Items

variable {k : ℝ}
variable {Ω : Type} [MeasurableSpace Ω]

/-- The index of a panel before its window is chosen. -/
structure PanelKey (L : Set Window) where
  W : L
  c : CutCode
  q : ℕ
  e : ℕ
  pole : ℚ
  sw : Bool
  j : Fin 2 → ℤ
  inside : ball (TopologicalSpace.denseSeq ℂ q) (1 / ((e : ℝ) + 1)) ⊆ points W.1

instance (L : Set Window) [Countable L] : Countable (PanelKey L) :=
  Function.Injective.countable
    (f := fun κ : PanelKey L => (κ.W, κ.c, κ.q, κ.e, κ.pole, κ.sw, κ.j)) (by
      rintro ⟨⟩ ⟨⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      rfl)

theorem panelCoverNear_of_parts
    (trackTurns : ∀ (hk : flowing k) (U : Window) (z : ℂ) (y : Ray)
    (hreg : Transfer.regular U z y) (θ : ℝ) (n : ℕ) {u r : ℝ}
    (hu : u ≤ Ray.endTime (around U z) y n) (W : Window) (hW : W ≤ hWin)
    (m : ℂ → ℂ) (arg : ℂ → ℝ) (turn : ℂ → ℂ → ℝ)
    (hm : DifferentiableOn ℂ m H) (hi : InjOn m H) (ha : Lift H m arg) (ht : PairLift H m turn)
    (hd : ∀ w ∈ H, Tendsto (turn w) (𝓝[≠] w) (𝓝 (arg w)))
    {x : ℝ} {p : ℝ → ℂ} (hp : PreTrack H m x (Passage.ray U z y k θ) u r p)
    (hpW : MapsTo p (Ioc u r) (points W)) {j : ℤ} {ρ : ℝ}
    (hfl : LaunchFlank (y n) u k (fun w => m ((x : ℂ) + w) - z) (fun w => arg ((x : ℂ) + w))
      j ρ),
      Track k x (θ - fullTurn * j) ⟨W, m, turn, arg⟩ (Passage.ray U z y k θ) u r p)
    (fieldTransfer : ∀ (hk : flowing k) (d : Background) (P : Measure Ω) [IsProbabilityMeasure P]
    (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld d.U) (γ : Ω → Fin 2 → Ray)
    (hF : OrdinaryFamily d k P z θ h γ) (V : Window) (hV : V ≤ d.U)
    (U' : Window) (hU' : ConformalDisk U') (hUV : closure (points U') ⊆ points V)
    (c : CutCode) (R : Ω → Store d.U) (M : Ω → Fld d.U) (hs : Saved d P z h γ c R M)
    (a : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (ha : ball a ρ ⊆ points U')
    (S : DiskSheet (U := d.U) z c U' a ρ) (sw : Bool) (pole : ℂ) (hpole : ‖pole‖ = 1)
    (K : HalfSheet S sw pole) (j : Fin 2 → ℤ) (W : Window) (hW : W ≤ hWin)
    (hWc : IsConnected (points W)) (hWk : IsCompact (closure (points W))),
      ∃ J : Store d.U × Fld d.U → Fld W, Measurable J ∧
      ∀ᵐ x ∂P, (∀ i, Transfer.regular d.U (z i) (γ x i)) →
        (∀ i, ((c i).1 : ℝ) ≤ Ray.endTime (around d.U (z i)) (γ x i) (c i).2) →
        R x = cutReport d.U z c (γ x) (d.gauge.pin (M x)) →
        R x ∈ TipReports z c U' a → S.Ordered sw pole (R x) →
        ∀ ρ' : Fin 2 → ℝ,
          (∀ i, LaunchFlank (γ x i (c i).2) ((c i).1 : ℝ) k
              (fun w => K.m (R x, (spot sw i : ℂ) + w) - z i)
              (fun w => K.arg (R x, (spot sw i : ℂ) + w)) (j i) (ρ' i) ∧
            ClearNear (fun w => K.m (R x, (spot sw i : ℂ) + w))
              (past z c (1 - i) (R x) ∪ (points U')ᶜ) (ρ' i)) →
          NearSpots W sw ρ' →
          coordField W (fun w => K.m (R x, w)) (fun w => K.arg (R x, w)) (chi k)
              (restrictField V (h x)) = J (R x, h x - M x) ∧
            (condDistrib (fun y => h y - M y) R P (R x)).map (fun Y => J (R x, Y)) ≪
              (armGate k sw θ j).steps.law.map (restrictField W))
    (capReading : ∀ (hk : flowing k) (hf : FlatTransition) (ho : OwnTests k) (hb : CollarTest)
    (d : Background) (P : Measure Ω) [IsProbabilityMeasure P]
    (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld d.U) (γ : Ω → Fin 2 → Ray)
    (hF : OrdinaryFamily d k P z θ h γ) (V : Window) (hV : V ≤ d.U)
    (U' : Window) (hU' : ConformalDisk U') (hUV : closure (points U') ⊆ points V)
    (c : CutCode) (R : Ω → Store d.U) (M : Ω → Fld d.U) (hs : Saved d P z h γ c R M)
    (a : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (ha : ball a ρ ⊆ points U')
    (S : DiskSheet (U := d.U) z c U' a ρ) (sw : Bool) (pole : ℂ) (hpole : ‖pole‖ = 1)
    (K : HalfSheet S sw pole) (j : Fin 2 → ℤ),
      ∃ 𝒯 : Set (Window × Set (Store d.U × HField)), 𝒯.Countable ∧
      (∀ t ∈ 𝒯, t.1 ≤ hWin ∧ IsConnected (points t.1) ∧ IsCompact (closure (points t.1)) ∧
        MeasurableSet t.2) ∧
      ∀ᵐ x ∂P, (∀ i, Transfer.regular d.U (z i) (γ x i)) →
        (∀ i, ((c i).1 : ℝ) ≤ Ray.endTime (around d.U (z i)) (γ x i) (c i).2) →
        R x = cutReport d.U z c (γ x) (d.gauge.pin (M x)) →
        R x ∈ TipReports z c U' a → S.Ordered sw pole (R x) →
        ∀ ρ' : Fin 2 → ℝ,
          (∀ i, LaunchFlank (γ x i (c i).2) ((c i).1 : ℝ) k
              (fun w => K.m (R x, (spot sw i : ℂ) + w) - z i)
              (fun w => K.arg (R x, (spot sw i : ℂ) + w)) (j i) (ρ' i) ∧
            ClearNear (fun w => K.m (R x, (spot sw i : ℂ) + w))
              (past z c (1 - i) (R x) ∪ (points U')ᶜ) (ρ' i)) →
          ∀ (e : Fin 2 → ℝ) (p : Fin 2 → ℝ → ℂ),
            (∀ i, PreTrack H (fun w => K.m (R x, w)) (spot sw i)
              (Passage.ray d.U (z i) (γ x i) k (θ i)) ((c i).1 : ℝ) (e i) (p i)) →
            ∃ t ∈ 𝒯, NearSpots t.1 sw ρ' ∧
              (∀ i, MapsTo (p i) (Ioc ((c i).1 : ℝ) (e i)) (points t.1)) ∧
              (∀ᵐ H' ∂(armGate k sw θ j).steps.law, (R x, H') ∈ t.2) ∧
              ∀ H', (R x, H') ∈ t.2 →
                restrictField t.1 H' = coordField t.1 (fun w => K.m (R x, w))
                  (fun w => K.arg (R x, w)) (chi k) (restrictField V (h x)) →
                (initialArc (p 0) ((c 0).1 : ℝ) (e 0)).Prefix
                    ((armGate k sw θ j).steps.line k (armGate k sw θ j).x
                      (armGate k sw θ j).α H') ∧
                  (initialArc (p 1) ((c 1).1 : ℝ) (e 1)).Prefix
                    ((armGate k sw θ j).steps.line k (armGate k sw θ j).y
                      (armGate k sw θ j).β H'))
    (hk : flowing k) (hc : ChartCodes) (hf : FlatTransition)
    (ho : OwnTests k) (hb : CollarTest)
    (d : Background) (P : Measure Ω) [IsProbabilityMeasure P]
    (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld d.U) (γ : Ω → Fin 2 → Ray)
    (hF : OrdinaryFamily d k P z θ h γ) (V : Window) (hV : V ≤ d.U)
    (L : Set Window) (hl : DiskList V L)
    (R : CutCode → Ω → Store d.U) (M : CutCode → Ω → Fld d.U)
    (hs : ∀ c, Saved d P z h γ c (R c) (M c)) :
    ∃ B : Set (Panel d.U), B.Countable ∧
      ∀ᵐ x ∂P, let a := fun i => Passage.ray d.U (z i) (γ x i) k (θ i);
        ∀ l r m n T s t, ClearPair V (a 0) (a 1) l r m n →
          s ∈ Ioo l T → T < r → t ∈ Ioo m n → (a 0).firstAt (a 1) T s t →
          ∀ d' ∈ Ioo l s, ∃ w ∈ B, ∃ u ∈ Ioo l d', ∃ v ∈ Ioo m t, ∃ p q,
            Usable k P (R w.c) (fun y => h y - M w.c y) w x
              (restrictField V (h x)) (a 0) (a 1) u r v n T s t p q := by
  have : Countable L := hl.1.to_subtype
  have hdisk : ∀ W : L, ConformalDisk W.1 := fun W => by
    obtain ⟨h1, -, f, hf'⟩ := hl.2.1 W.1 W.2
    exact ⟨h1, f, hf'⟩
  have hsubV : ∀ W : L, closure (points W.1) ⊆ points V := fun W => (hl.2.1 W.1 W.2).2.1
  have hρ : ∀ e : ℕ, (0 : ℝ) < 1 / ((e : ℝ) + 1) := fun e => by positivity
  have hpole : ∀ p₀ : ℚ, ‖cis p₀‖ = 1 := fun p₀ => Complex.norm_exp_ofReal_mul_I _
  let S : ∀ (W : L) (c : CutCode) (q e : ℕ),
      ball (TopologicalSpace.denseSeq ℂ q) (1 / ((e : ℝ) + 1)) ⊆ points W.1 →
      DiskSheet (U := d.U) z c W.1 (TopologicalSpace.denseSeq ℂ q) (1 / ((e : ℝ) + 1)) :=
    fun W c q e hin => Classical.choice (nonempty_diskSheet hc (hdisk W) (hρ e) hin)
  let Sk : ∀ κ : PanelKey L, DiskSheet (U := d.U) z κ.c κ.W.1
      (TopologicalSpace.denseSeq ℂ κ.q) (1 / ((κ.e : ℝ) + 1)) :=
    fun κ => S κ.W κ.c κ.q κ.e κ.inside
  let Kk : ∀ κ : PanelKey L, HalfSheet (Sk κ) κ.sw (cis κ.pole) := fun κ =>
    Classical.choice (nonempty_halfSheet (Sk κ) κ.sw (hpole _) (hdisk _) (hρ _) κ.inside)
  have hE := fun κ : PanelKey L => capReading hk hf ho hb d P z θ h γ hF V hV κ.W.1
    (hdisk _) (hsubV _) κ.c (R κ.c) (M κ.c) (hs _) _ _ (hρ _) κ.inside (Sk κ) κ.sw
    (cis κ.pole) (hpole _) (Kk κ) κ.j
  choose 𝒯 h𝒯c h𝒯 hEae using hE
  have hC := fun (κ : PanelKey L) (t : 𝒯 κ) => fieldTransfer hk d P z θ h γ hF V hV κ.W.1
    (hdisk _) (hsubV _) κ.c (R κ.c) (M κ.c) (hs _) _ _ (hρ _) κ.inside (Sk κ) κ.sw
    (cis κ.pole) (hpole _) (Kk κ) κ.j t.1.1 (h𝒯 κ t.1 t.2).1 (h𝒯 κ t.1 t.2).2.1
    (h𝒯 κ t.1 t.2).2.2.1
  choose J hJm hJae using hC
  let panel : (Σ κ : PanelKey L, 𝒯 κ) → Panel d.U := fun x =>
    { c := x.1.c
      g := armGate k x.1.sw θ x.1.j
      W := x.2.1.1
      C := fun r => (Kk x.1).gate x.2.1.1 r
      J := J x.1 x.2
      S := x.2.1.2
      cap := fun _ => rfl
      into := (h𝒯 x.1 x.2.1 x.2.2).1
      mapM := (Kk x.1).measm
      argM := (Kk x.1).measa
      turnM := (Kk x.1).meast
      readM := hJm x.1 x.2
      testM := (h𝒯 x.1 x.2.1 x.2.2).2.2.2 }
  have : ∀ κ, Countable (𝒯 κ) := fun κ => (h𝒯c κ).to_subtype
  refine ⟨range panel, countable_range panel, ?_⟩
  filter_upwards [ae_regular_rays hF, rayGeometry d P hF, interiorTips d P hF,
    ae_all_iff.2 (fun c => (hs c).2.1), ae_all_iff.2 hEae,
    ae_all_iff.2 (fun κ => ae_all_iff.2 (hJae κ))] with x hreg hgeo hX hR hE' hJ'
  intro a l r m n T s t hp hs' hT ht hfirst d' hd'
  obtain ⟨U', c, q, e, hu, hv, hcn, hin, htr⟩ :=
    jointTracks d z (γ x) hreg θ V hV L hl hp hs' hT ht hfirst hd'
  have hRx : R c x = cutReport d.U z c (γ x) (d.gauge.pin (M c x)) := by
    rw [hR c]
    rfl
  obtain ⟨p₀, sw, htr⟩ := htr (S U' c q e hin) (d.gauge.pin (M c x))
  obtain ⟨hTip, hOrd, p, hpt, hext⟩ := htr (Kk ⟨U', c, q, e, p₀, sw, 0, hin⟩)
  obtain ⟨j, ρ', hfl⟩ := gateData hk d z (γ x) hreg hgeo θ c hcn (fun i => hX i _ _ (hcn i)) U'.1
    (TopologicalSpace.denseSeq ℂ q) (1 / ((e : ℝ) + 1)) (S U' c q e hin) sw (cis p₀) (hpole _)
    (Kk ⟨U', c, q, e, p₀, sw, 0, hin⟩) (d.gauge.pin (M c x)) hTip ![r, n] p hpt
  rw [← hRx] at hTip hOrd hpt hfl
  let κ : PanelKey L := ⟨U', c, q, e, p₀, sw, j, hin⟩
  obtain ⟨t', ht', hnear, hmaps, hae, hpre⟩ :=
    hE' κ hreg hcn hRx hTip hOrd ρ' hfl ![r, n] p hpt
  have hJx := hJ' κ ⟨t', ht'⟩ hreg hcn hRx hTip hOrd ρ' hfl hnear
  have hWH : points t'.1 ⊆ H := (h𝒯 κ t' ht').1
  have hsub : reportDomain z c U'.1 (TopologicalSpace.denseSeq ℂ q) (1 / ((e : ℝ) + 1))
      (R c x) ⊆ points V := by
    refine Subset.trans ?_ (subset_closure.trans (hsubV U'))
    unfold reportDomain
    split_ifs
    · exact (connectedComponentIn_subset _ _).trans diff_subset
    · exact hin
  obtain ⟨hd1, hb1, hl1, hpl, htd⟩ := (Kk κ).chart (R c x)
  refine ⟨panel ⟨κ, ⟨t', ht'⟩⟩, ⟨_, rfl⟩, ((c 0).1 : ℝ), hu, ((c 1).1 : ℝ), hv, p 0, p 1,
    armGate_valid _ _ _ _, ?_, ?_, hJx.2, hae, ?_, ?_, hext, ?_⟩
  · refine ⟨hWH, (h𝒯 κ t' ht').2.1, hd1.mono hWH, hb1.injOn.mono hWH,
      fun w hw => hsub (hb1.mapsTo (hWH hw)), ⟨hl1.1.mono hWH, fun w hw => hl1.2 w (hWH hw)⟩,
      ⟨hpl.1.mono fun w hw => ⟨hWH hw.1, hWH hw.2.1, hw.2.2⟩,
        fun w hw w' hw' hne => hpl.2 w (hWH hw) w' (hWH hw') hne⟩,
      fun w hw => htd w (hWH hw)⟩
  · intro H' hH'
    exact hJx.1.trans hH'.symm
  · have h0 := trackTurns hk d.U (z 0) (γ x 0) (hreg 0) (θ 0) (c 0).2 (hcn 0) t'.1
      (h𝒯 κ t' ht').1 _ _ _ hd1 hb1.injOn hl1 hpl htd (hpt 0) (hmaps 0) (hfl 0).1
    rw [← (gateOf_spot k sw (θ 0 - fullTurn * j 0) (θ 1 - fullTurn * j 1)).1] at h0
    exact h0
  · have h1 := trackTurns hk d.U (z 1) (γ x 1) (hreg 1) (θ 1) (c 1).2 (hcn 1) t'.1
      (h𝒯 κ t' ht').1 _ _ _ hd1 hb1.injOn hl1 hpl htd (hpt 1) (hmaps 1) (hfl 1).1
    rw [← (gateOf_spot k sw (θ 0 - fullTurn * j 0) (θ 1 - fullTurn * j 1)).2] at h1
    exact h1
  · intro H' hS hH'
    exact hpre H' hS (hH'.trans hJx.1.symm)


end IGBlueprint.Lib.N27_3
