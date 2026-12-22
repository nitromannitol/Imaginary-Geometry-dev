import IGBlueprint.Lib.N25_1FinLocN
import IGBlueprint.S25Germ

/-!
# Node 25.1: the local σ-algebra of a family of rays

`exists_local`: for a window `O` there are an integer `N` (zero in a proper window) and a σ-algebra
`L`, local for `O`, from which every ray started in `O`, turned by `N` and stopped at the exits of
windows exhausting its component of `O`, is read. `exists_fd`: the data of the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real ENNReal

namespace IGBlueprint.Lib.N25_1Fin

open N22_1Fin LQGMetric LQGMetric.MarkovZB

/-- The statement of node 21.2. -/
def H21 : Prop := ∀ (p : Seed), p.good →
  (∃! ν : Measure (WPField p.r), IsWPField ν) ∧ ∃ J : Measure (PlanePair p), IsEntrance p J

/-- The statement of node 22.1. -/
def H22 : Prop := ∀ (p : Seed) (U : Window) (m : ℂ → ℝ), p.good → properData U m →
    (∀ V, exitWindow V U →
      let J := exitJoint p m V U
      (∃! J' : Measure (ExitPair U), ExitPrescription p m V J') ∧
      (∀ τ, exitStop V J τ → posterior J τ) ∧
      ∀ O, exitWindow O U → insideCompactly V O →
        HasLawOn (exitJoint p m O U) (exitRestrict V) J ∧ (PlaneGraph p → ExitGraph p m V O U)) ∧
    (∃ V, Exhausts U V) ∧
    (∀ V, Exhausts U V → ∃! J, Maximal p U m V J) ∧
    (PlaneGraph p → ProperGraph p U m)

theorem exitLaws_of (H : H22) {p : Seed} (hp : p.good) {V : Window} {m : ℂ → ℝ}
    (hV : properData V m) : ExitLaws p V m := by
  obtain ⟨h1, h2, h3, -⟩ := H p V m hp hV
  have hex : Exhausts V (exhauster V) := Classical.epsilon_spec h2
  refine ⟨hV, hex, fun W hW => exitJoint_spec (h1 W hW).1.exists, fun W O hW hO hWO =>
    ((h1 W hW).2.2 O hO hWO).1.2, ?_⟩
  exact Classical.epsilon_spec (p := Maximal p V m (exhauster V)) (h3 _ hex).exists

/-- What is used of the entrance law. -/
structure EntLaws (p : Seed) : Prop where
  pres : PlanePrescription p (entrance p)
  full : ∀ᵐ y ∂entrance p, Full y.1
  ray : ∀ W : Window, (0 : ℂ) ∈ points W → IsCompact (closure (points W)) →
      ∀ᵐ a ∂(entrance p).map Prod.fst, a ∈ Starts ∧ Leaves W a

theorem entLaws_of (H : H21) {p : Seed} (hp : p.good) : EntLaws p := by
  have h1 : IsEntrance p (entrance p) := Classical.epsilon_spec (H p hp).2
  refine ⟨h1.2.1, ?_, fun W h0 hW => ?_⟩
  · filter_upwards [h1.2.2.1, ae_entrance_starts hp h1.1.1] with y a1 a2
    exact full_of a1 a2.1 a2.2.2.2
  · rw [h1.1.1]
    filter_upwards [ae_rayLaw_starts hp] with a ha
    exact ⟨ha.1, leaves_of h0 (Starts.tendsto ha.1) ha.1.1.2.1 (ha.2.2.2 W ⊤ ⟨hW, subset_univ _⟩)⟩

theorem bg_cases {b : Background} {p : Seed} (hf : b.fits p) :
    (b.U ≠ ⊤ ∧ ∃ U m, b = .proper U m ∧ Greenian U ∧ Harmonic (points U) m ∧
      IsConnected (points U)) ∨ (b.U = ⊤ ∧ b = .plane p.r) := by
  obtain ⟨hv, hc, hg⟩ := hf
  obtain ⟨U, m, g⟩ := b
  rcases hv with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
  · refine Or.inl ⟨h2, U, m, ?_, h1, h3, hc⟩
    have h4' : g = .absolute := h4
    rw [h4']; rfl
  · refine Or.inr ⟨h1, ?_⟩
    have h1' : U = ⊤ := h1
    have h2' : m = 0 := h2
    have h3' : g = .turns p.r := hg h1
    rw [h1', h2', h3']; rfl

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The data of the field. -/
theorem exists_fd {b : Background} {p : Seed} (hp : p.good) (hf : b.fits p) {h : Ω → Fld b.U}
    (hh : Measurable h) (hl : P.map h = b.law) :
    ∃ r, Nonempty (Fd b P h r) ∧ (b.U = ⊤ → r = p.r) := by
  rcases bg_cases hf with ⟨hU, U, m, rfl, h1, h2, -⟩ | ⟨-, rfl⟩
  · have hm : LocallyIntegrableOn m (points U) :=
      (N25_2.continuousOn_of_harmonic h2).locallyIntegrableOn U.isOpen.measurableSet
    have e : (Background.proper U m).law = gffLaw U m := ite_eq_right hU
    have h3 : GFF P h m := gff_map hm (N25_2.gff_gffLaw h1.2 hm) inferInstance hh
      (hl.trans (e.trans Measure.map_id.symm))
    exact ⟨0, ⟨fdProper h1 h2 h3⟩, fun h => absurd h hU⟩
  · exact ⟨p.r, ⟨fdPlane (N21_3Fin.r_pos hp) hh hl⟩, fun _ => rfl⟩

omit [IsProbabilityMeasure P] in
theorem given_congr {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {F : Ω → X} {G G' : Ω → Y}
    {K : X → Measure Y} (h : Given P F G K) (hG : ∀ᵐ x ∂P, G x = G' x) : Given P F G' K := by
  refine ⟨h.1, h.2.1.congr hG, h.2.2.1, h.2.2.2.1, fun A B hA hB => ?_⟩
  rw [← h.2.2.2.2 A B hA hB]
  refine measure_congr (hG.mono fun x hx => propext ?_)
  show F x ∈ A ∧ G' x ∈ B ↔ F x ∈ A ∧ G x ∈ B
  rw [hx]

/-- The product rule for rays that are only almost everywhere measurable. -/
theorem prod_rule' {n : ℕ} {Y : Type} [MeasurableSpace Y] {h : Ω → Y} {γ : Ω → Fin n → Ray}
    (hh : Measurable h) (hγ : ∀ i, AEMeasurable (fun x => γ x i) P) (hI : IndependentOver P h γ)
    (D : Fin n → Set Ω) (hD : ∀ i, MeasurableSet[cmp (observed fun x => (h x, γ x i)) P] (D i)) :
    cp (observed h) P (⋂ i, D i) =ᵐ[P] fun x => ∏ i, cp (observed h) P (D i) x := by
  let γ' : Ω → Fin n → Ray := fun x i => (hγ i).mk _ x
  have he : ∀ᵐ x ∂P, ∀ i, γ x i = γ' x i := ae_all_iff.2 fun i => (hγ i).ae_eq_mk
  obtain ⟨K, hK, hK'⟩ := hI
  refine prod_rule hh (γ := γ') (fun i => (hγ i).measurable_mk)
    ⟨K, given_congr hK (he.mono fun x hx => funext hx), hK'⟩ D fun i => ?_
  obtain ⟨hDm, _, ⟨C, hC, rfl⟩, hDC⟩ := hD i
  refine ⟨hDm, _, ⟨C, hC, rfl⟩, ?_⟩
  filter_upwards [hDC, he] with x h1 h2
  rw [h1]
  show (h x, γ x i) ∈ C ↔ (h x, γ' x i) ∈ C
  rw [h2 i]

theorem around_top {U : Window} (hU : U = ⊤) (z : ℂ) : around U z = ⊤ := ite_eq_left hU

omit [IsProbabilityMeasure P] in
/-- Regularity of all the rays. -/
theorem ae_rg (H1 : H21) (H2 : H22) {b : Background} {p : Seed} (hp : p.good) {n : ℕ}
    {z : Fin n → ℂ} {θ : Fin n → ℝ} {h : Ω → Fld b.U} {γ : Ω → Fin n → Ray}
    (hf : RayFamily b p P z θ h γ) : ∀ᵐ x ∂P, ∀ i, Rg p (around b.U (z i)) (γ x i) := by
  refine ae_all_iff.2 fun i => ?_
  obtain ⟨hz, -, hs⟩ := hf.2.2.2.1 i
  rcases bg_cases hf.1 with ⟨hU, U, m, rfl, h1, h2, h3⟩ | ⟨hU, rfl⟩
  · have hs' := (ite_eq_right hU ▸ hs : HasLawOn P _ _)
    exact rg_proper (exitLaws_of H2 hp (N30_2Around.properData_around _ h1 hU h3 h2 hz)) hs'
  · obtain ⟨e, he, hal⟩ := (ite_eq_left hU ▸ hs : ∃ e : Ω → PlaneRay, _)
    have hE := entLaws_of H1 hp
    have hfull := hE.full
    rw [← he.2] at hfull
    filter_upwards [hal, ae_of_ae_map he.1 hfull] with x ⟨j, _, hj⟩ hx
    rw [hj, around_top hU]
    exact rg_plane hx j

omit [IsProbabilityMeasure P] mΩ in
theorem locS_bot {H O : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hO : O ≤ mΩ) (hH : H ≤ mΩ) :
    LocS H O ⊥ P := by
  refine ⟨bot_le, fun B hB D hD => ?_⟩
  rcases MeasurableSpace.measurableSet_bot_iff.1 hD with rfl | rfl
  · simp
  · rw [univ_inter, setIntegral_univ, cp, integral_condExp hO, integral_indicator (hH _ hB),
      setIntegral_const, smul_eq_mul, mul_one]

/-- **The local σ-algebra of a family.** -/
theorem exists_local (H1 : H21) (H2 : H22) {b : Background} {p : Seed} (hp : p.good) {n : ℕ}
    {z : Fin n → ℂ} {θ : Fin n → ℝ} {h : Ω → Fld b.U} {γ : Ω → Fin n → Ray}
    (hf : RayFamily b p P z θ h γ) (hh : Measurable h) {O : Window} (hO : O ≤ b.U) :
    ∃ (N : Ω → ℤ) (L : MeasurableSpace Ω) (W : Fin n → ℕ → Window),
      (b.U ≠ ⊤ → ∀ x, N x = 0) ∧ LocS (mΩ := mΩ) (observed h) (sees b h O) L P ∧
      ∀ i, z i ∈ points O → Wins O (z i) (W i) ∧ ∀ k, Measurable[Com (mΩ := mΩ) L P] fun x =>
        (Ray.stop (around b.U (z i)) (W i k) (γ x i)).addIndex (N x) := by
  obtain ⟨r, ⟨F⟩, hFr⟩ := exists_fd hp hf.1 hh hf.2.2.1.2
  have hle := F.le O hO
  have hγ : ∀ i, AEMeasurable (fun x => γ x i) P := fun i => (hf.2.2.2.1 i).2.1
  -- one ray
  have hone : ∃ N : Ω → ℤ, (b.U ≠ ⊤ → ∀ x, N x = 0) ∧ ∀ i, z i ∈ points O →
      ∃ W, Wins O (z i) W ∧ RayLoc b P h (around b.U (z i)) (fun x => γ x i) N O W := by
    rcases bg_cases hf.1 with ⟨hU, U, m, rfl, h1, h2, h3⟩ | ⟨hU, rfl⟩
    · refine ⟨fun _ => 0, fun _ _ => rfl, fun i hi => ?_⟩
      obtain ⟨hz, -, hs⟩ := hf.2.2.2.1 i
      have hs' := (ite_eq_right hU ▸ hs : HasLawOn P _ _)
      obtain ⟨W, hW⟩ := exists_wins hi
      exact ⟨W, hW, rayLoc_proper F (exitLaws_of H2 hp
        (N30_2Around.properData_around _ h1 hU h3 h2 hz)) (hγ i) hs' hO hW⟩
    · have hr : r = p.r := hFr rfl
      subst hr
      have hN : ∃ N : Ω → ℤ, (points O).Nonempty → ∀ x, (Background.plane p.r).gauge.localize O
          (h x) = shift (restrictField O (h x)) (N x * p.r) := by
        by_cases hO' : (points O).Nonempty
        · choose N hN using fun x => exists_turn_loc (N21_3Fin.r_pos hp) hO' (h x)
          exact ⟨N, fun _ => hN⟩
        · exact ⟨fun _ => 0, fun h => absurd h hO'⟩
      obtain ⟨N, hN⟩ := hN
      refine ⟨N, fun h => absurd hU h, fun i hi => ?_⟩
      obtain ⟨hz, -, hs⟩ := hf.2.2.2.1 i
      obtain ⟨e, he, hal⟩ := (ite_eq_left hU ▸ hs : ∃ e : Ω → PlaneRay, _)
      have hE := entLaws_of H1 hp
      obtain ⟨W, hW⟩ := exists_wins hi
      refine ⟨W, hW, ?_⟩
      rw [around_top hU]
      exact rayLoc_plane hp hE.pres hE.full hE.ray F (hγ i) he hal hi hW (hN ⟨_, hi⟩)
  obtain ⟨N, hN0, hN⟩ := hone
  -- all rays
  have hall : ∀ i, ∃ (S : ℕ → MeasurableSpace Ω) (W : ℕ → Window), Monotone S ∧
      (∀ k, LocS (observed h) (sees b h O) (S k) P) ∧
      (∀ k, S k ≤ cmp (observed fun x => (h x, γ x i)) P) ∧ (z i ∈ points O → Wins O (z i) W ∧
        ∀ k, Measurable[Com (S k ⊔ sees b h O) P] fun x =>
          (Ray.stop (around b.U (z i)) (W k) (γ x i)).addIndex (N x)) := fun i => by
    by_cases hi : z i ∈ points O
    · obtain ⟨W, hW, S, h1, h2, h3, h4⟩ := hN i hi
      exact ⟨S, W, h1, h2, h3, fun _ => ⟨hW, h4⟩⟩
    · exact ⟨fun _ => ⊥, fun _ => default, monotone_const, fun _ => locS_bot (hle.trans hh.comap_le)
        hh.comap_le, fun _ => bot_le, fun h => absurd h hi⟩
  choose S W hS1 hS2 hS3 hS4 using hall
  let L : ℕ → MeasurableSpace Ω := fun k => (⨆ i, S i k) ⊔ sees b h O
  have hL : Monotone L := fun k l hkl =>
    sup_le_sup_right (iSup_mono fun i => hS1 i hkl) _
  refine ⟨N, ⨆ k, L k, W, hN0, LocS.iSup_mono hle hh.comap_le hL fun k => ?_, fun i hi => ?_⟩
  · refine (locS_family hle hh.comap_le (fun i => hS2 i k) fun D hD => ?_).sup hle hh.comap_le
    exact prod_rule' hh hγ hf.2.2.2.2 D fun i => hS3 i k _ (hD i)
  · obtain ⟨h1, h2⟩ := hS4 i hi
    refine ⟨h1, fun k => (h2 k).mono (com_mono ?_) le_rfl⟩
    exact (sup_le_sup_right (le_iSup (fun j => S j k) i) _).trans (le_iSup L k)

end IGBlueprint.Lib.N25_1Fin
