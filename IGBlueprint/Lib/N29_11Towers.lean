import IGBlueprint.Lib.N29_11CommonSeed
import IGBlueprint.Lib.N29_1Secants
import IGBlueprint.Lib.N28_2Copies
import IGBlueprint.Lib.N28_4NoSplit
import IGBlueprint.Lib.N28_4Polarity
import IGBlueprint.Lib.N27_5BankOpen

/-!
# Node 29.11: the lifts of two rays from one seed

A second sample from the seed, the two interlacing towers of lifts, tameness of a sampled ray,
and the continuous lift about one seed of a ray from another seed.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_11

open N29_1
open IGBlueprint.Lib.N28_4 (Tame)

variable {Ω : Type} [MeasurableSpace Ω] {b : Background} {P : Measure Ω} {k : ℝ}

/-- On the whole plane a background fitting a flow seed is the standard one. -/
theorem flow_plane (hk : flowing k) (hfit : b.fits (.flow k 0 0)) (hu : b.U = ⊤) :
    b = Background.plane (Seed.flow k 0 0).r := by
  have hrpos : 0 < (Seed.flow k 0 0).r := N21_2.seed_r_pos (PlaneTurn.flow_good hk)
  obtain ⟨hvalid, -, hgauge⟩ := hfit
  have hg := hgauge hu
  obtain ⟨U, m, g⟩ := b
  subst hu
  change g = .turns (Seed.flow k 0 0).r at hg
  rcases hvalid with hproper | ⟨-, hm, -⟩
  · exact absurd rfl hproper.2.1
  · change m = 0 at hm
    subst hm hg
    rfl

/-! ### The towers of lifts -/

/-- The lifts of the logarithmic path of a plane ray. -/
def lifts (γ : Ray) : ℤ → ℝ → ℂ := fun i t => deck i (Ray.logPath ⊤ γ t)

/-- The ray lives on the whole clock and all its lifts are proper lines. -/
def Lines (γ : Ray) : Prop := (∀ t, Ray.live ⊤ γ t) ∧ ∀ i, ProperLine (lifts γ i)

/-- The first tower passes between two consecutive lines of the second. -/
def Interlace (F G : ℤ → ℝ → ℂ) : Prop := ∃ j : ℤ, Up (G 0) (F j) ∧ Up (F j) (G 1)

theorem lifts_addIndex (γ : Ray) (m i : ℤ) : lifts (Ray.addIndex γ m) i = lifts γ (i + m) := by
  funext t
  simp only [lifts, N27_1.TurnShift.logPath_addIndex, deck_deck]
  rw [add_comm]

theorem lifts_deck (γ : Ray) (i : ℤ) (t : ℝ) : lifts γ i t = deck i (lifts γ 0 t) := by
  simp only [lifts, deck_zero]

theorem lifts_translate (γ : Ray) (i : ℤ) (t : ℝ) :
    lifts γ i t = lifts γ 0 t + ((fullTurn * (i : ℝ) : ℝ) : ℂ) * Complex.I := by
  simp only [lifts, deck]
  push_cast
  ring

theorem Lines.addIndex {γ : Ray} (h : Lines γ) (m : ℤ) : Lines (Ray.addIndex γ m) :=
  ⟨h.1, fun i => by rw [lifts_addIndex]; exact h.2 _⟩

theorem Lines.tower {γ : Ray} (h : Lines γ) : Tower (lifts γ) :=
  ⟨h.2, lifts_translate γ⟩

theorem Interlace.addIndex {γ δ : Ray} (h : Interlace (lifts γ) (lifts δ)) (m n : ℤ) :
    Interlace (lifts (Ray.addIndex γ m)) (lifts (Ray.addIndex δ n)) := by
  obtain ⟨j, h1, h2⟩ := h
  refine ⟨j + n - m, ?_, ?_⟩ <;>
    rw [lifts_addIndex, lifts_addIndex, show j + n - m + m = j + n by ring]
  · exact above_shift (lifts_deck δ) (lifts_deck γ) 0 j n h1
  · exact above_shift (lifts_deck γ) (lifts_deck δ) j 1 n h2

theorem addIndex_cancel (a c : Ray) (n m : ℤ) (h : Ray.addIndex a n = Ray.addIndex c m) :
    a = Ray.addIndex c (m - n) := by
  have h' := congrArg (fun r => Ray.addIndex r (-n)) h
  simp only [N34_3.ray_addIndex_addIndex] at h'
  rw [add_neg_cancel, ← sub_eq_add_neg] at h'
  rw [← h']
  funext q
  change a q = (a q).addIndex 0
  generalize a q = e'
  cases e'
  simp [PlaneRay.addIndex]

/-- Two samples of one plane field at angles in increasing order below a full turn. -/
theorem ae_lines_of_angles {p : Seed} (hp : p.good) (hk : p.q < 4)
    (hturn : p.r / p.σ = 2 * π)
    {μ : Measure Ω} {H : Ω → PlaneField} {δ ε : Ω → Ray} {φ ψ : ℝ}
    (hfit : (Background.plane p.r).fits p) (hμ : IsProbabilityMeasure μ)
    (hH : HasLawOn μ H (Background.plane p.r).law)
    (hsδ : RaySample (.plane p.r) p μ 0 φ H δ) (hsε : RaySample (.plane p.r) p μ 0 ψ H ε)
    (hind : IndependentOver μ H (fun x => ![δ x, ε x]))
    (h0 : 0 ≤ φ) (h01 : φ < ψ) (h1 : ψ < 2 * π) :
    ∀ᵐ x ∂μ, Lines (δ x) ∧ Lines (ε x) ∧
      (∀ i, Above (lifts (δ x) i) (lifts (δ x) (i + 1))) ∧
      (∀ i, Above (lifts (ε x) i) (lifts (ε x) (i + 1))) ∧
      ∃ i, Above (lifts (δ x) i) (lifts (ε x) 0) ∧ Above (lifts (ε x) 0) (lifts (δ x) (i + 1)) := by
  have hg : conicPair p μ ![φ, ψ] H (fun x => ![δ x, ε x]) := by
    refine ⟨hfit, hμ, hH, ?_, hind⟩
    rw [Fin.forall_fin_two]
    exact ⟨hsδ, hsε⟩
  have h29 := n29_1 (p := p) (P := μ) (θ := ![φ, ψ]) (h := H) (γ := fun x => ![δ x, ε x])
    (hp := hp) (hk := hk) (hg := hg) (ha := h0) (hb := h01) (hc := hturn ▸ h1)
  filter_upwards [h29] with x hx
  obtain ⟨-, -, hlines, hbet⟩ := hx
  have hδ : Lines (δ x) := by
    have h : ∀ i, (Passage.logLine ⊤ (δ x) p φ i).line := fun i => (hlines i 0).1
    refine ⟨eq_univ_iff_forall.1 (h 0).1, fun i => ?_⟩
    exact ⟨(h i).2.1, (h i).2.2.1, (h i).2.2.2.1, (h i).2.2.2.2⟩
  have hε : Lines (ε x) := by
    have h : ∀ i, (Passage.logLine ⊤ (ε x) p ψ i).line := fun i => (hlines 0 i).2.1
    refine ⟨eq_univ_iff_forall.1 (h 0).1, fun i => ?_⟩
    exact ⟨(h i).2.1, (h i).2.2.1, (h i).2.2.2.1, (h i).2.2.2.2⟩
  have hb : ∀ j, ∃ i, range (lifts (ε x) j) ⊆
      closure (upSet (lifts (δ x) i)) ∩ closure (downSet (lifts (δ x) (i + 1))) := fun j => hbet j
  have hstepF : ∀ i, Above (lifts (δ x) i) (lifts (δ x) (i + 1)) :=
    (comparable_of_between hδ.2 (lifts_translate (δ x)) (hε.2 0) (hb 0)).1
  obtain ⟨i₀, hi₀⟩ := hb 0
  have h1' : Above (lifts (δ x) i₀) (lifts (ε x) 0) := fun _ hz => (hi₀ hz).1
  have h2' : Above (lifts (ε x) 0) (lifts (δ x) (i₀ + 1)) :=
    above_of_below (hε.2 0) (hδ.2 _) fun _ hz => (hi₀ hz).2
  have h3 : Above (lifts (δ x) (i₀ + 1)) (lifts (ε x) 1) := by
    simpa using above_shift (lifts_deck (δ x)) (lifts_deck (ε x)) i₀ 0 1 h1'
  have h4 : Above (lifts (ε x) 0) (lifts (ε x) 1) :=
    Above.trans (hε.2 0) (hδ.2 _) h2' h3
  refine ⟨hδ, hε, hstepF, fun i => ?_, i₀, h1', h2'⟩
  have := above_shift (lifts_deck (ε x)) (lifts_deck (ε x)) 0 1 i h4
  rwa [zero_add, add_comm 1 i] at this

/-- Canonical samples at any two angles below a full turn have interlacing towers. -/
theorem ae_interlace {p : Seed} (hp : p.good) (hk : p.q < 4)
    (hturn : p.r / p.σ = 2 * π)
    {μ : Measure Ω} {H : Ω → PlaneField} {S : ℝ → PlaneField → Ray}
    (hfit : (Background.plane p.r).fits p) (hμ : IsProbabilityMeasure μ)
    (hH : HasLawOn μ H (Background.plane p.r).law)
    (hS : ∀ φ, RaySample (.plane p.r) p μ 0 φ H (fun x => S φ (H x)))
    (hind : ∀ α β, IndependentOver μ H (fun x => ![S α (H x), S β (H x)]))
    {φ ψ : ℝ} (hφ : 0 ≤ φ ∧ φ < 2 * π) (hψ : 0 ≤ ψ ∧ ψ < 2 * π) :
    ∀ᵐ x ∂μ, Lines (S φ (H x)) ∧ Lines (S ψ (H x)) ∧
      Interlace (lifts (S φ (H x))) (lifts (S ψ (H x))) := by
  have core := fun (α β : ℝ) (hα : 0 ≤ α) (hαβ : α < β) (hβ : β < 2 * π) =>
    ae_lines_of_angles (p := p) hp hk hturn hfit hμ hH (hS α) (hS β) (hind α β) hα hαβ hβ
  rcases lt_trichotomy φ ψ with hlt | heq | hlt
  · filter_upwards [core _ _ hφ.1 hlt hψ.2] with x hx
    obtain ⟨h1, h2, -, -, i, ha, hb⟩ := hx
    refine ⟨h1, h2, i + 1, hb, ?_⟩
    have h := above_shift (lifts_deck (S φ (H x))) (lifts_deck (S ψ (H x))) i 0 1 ha
    rw [zero_add] at h
    exact h
  · rw [← heq]
    have two : ∀ᵐ x ∂μ, Lines (S φ (H x)) ∧
        ∀ i, Above (lifts (S φ (H x)) i) (lifts (S φ (H x)) (i + 1)) := by
      by_cases h00 : φ = 0
      · filter_upwards [core φ π hφ.1 (by rw [h00]; exact Real.pi_pos)
          (by linarith [Real.pi_pos])] with x hx
        exact ⟨hx.1, hx.2.2.1⟩
      · filter_upwards [core 0 φ le_rfl (lt_of_le_of_ne hφ.1 (Ne.symm h00)) hφ.2] with x hx
        exact ⟨hx.2.1, hx.2.2.2.1⟩
    filter_upwards [two] with x hx
    refine ⟨hx.1, hx.1, 0, ?_, ?_⟩
    · exact fun z hz => ((hx.1.2 0).subset_closure_sides hz).1
    · have h := hx.2 0
      rw [zero_add] at h
      exact h
  · filter_upwards [core _ _ hψ.1 hlt hφ.2] with x hx
    obtain ⟨h1, h2, -, -, i, ha, hb⟩ := hx
    refine ⟨h2, h1, -i, ?_, ?_⟩
    · have := above_shift (lifts_deck (S ψ (H x))) (lifts_deck (S φ (H x))) i 0 (-i) ha
      rwa [add_neg_cancel, zero_add] at this
    · have := above_shift (lifts_deck (S φ (H x))) (lifts_deck (S ψ (H x))) 0 (i + 1) (-i) hb
      rwa [zero_add, show i + 1 + -i = 1 by ring] at this

/-- The towers of two samples from one seed are proper lines and interlace. -/
theorem ae_two_rays {z : ℂ} {α β : ℝ} (hk : flowing k) (hfit : b.fits (.flow k 0 0))
    (hu : b.U = ⊤) (hP : IsProbabilityMeasure P) {h : Ω → Fld b.U} (hh : HasLawOn P h b.law)
    {X Y : Ω → Ray} (hX : RaySample b (.flow k 0 0) P z α h X)
    (hY : RaySample b (.flow k 0 0) P z β h Y) :
    ∀ᵐ x ∂P, Lines (X x) ∧ Lines (Y x) ∧ Interlace (lifts (X x)) (lifts (Y x)) := by
  haveI := hP
  obtain ⟨p, hpdef⟩ : ∃ p : Seed, Seed.flow k 0 0 = p := ⟨_, rfl⟩
  have hp : p.good := hpdef ▸ PlaneTurn.flow_good hk
  have hk4 : p.q < 4 := hpdef ▸ hk.2
  have hturn : (2 * π) * p.σ = p.r := hpdef ▸ PlaneTurn.flow_turn hk.1
  have hσ : 0 < p.σ := hpdef ▸ N28_4.chi_pos28 hk
  have hrpos : 0 < p.r := N21_2.seed_r_pos hp
  have hb := flow_plane hk hfit hu
  rw [hpdef] at hb hfit hX hY
  subst hb
  have hdiv : p.r / p.σ = 2 * π := by rw [← hturn]; field_simp
  obtain ⟨F, hF⟩ : ∃ F, PlaneVersion p F := by
    have h28 := n28_3 k 0 0 hk (by have := N28_4.chi_pos28 hk; linarith)
    exact hpdef ▸ h28.2.2.2.1
  obtain ⟨H, J, S, hHlaw, hS, hSs, h0, h1⟩ := recentred_pair hp hF hh.1 hX hY
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have red : ∀ θ : ℝ, (0 ≤ toIcoMod h2π 0 θ ∧ toIcoMod h2π 0 θ < 2 * π) ∧
      θ = toIcoMod h2π 0 θ + 2 * π * (toIcoDiv h2π 0 θ : ℝ) := by
    intro θ
    refine ⟨by simpa using toIcoMod_mem_Ico h2π 0 θ, ?_⟩
    have h := toIcoMod_add_toIcoDiv_zsmul h2π 0 θ
    rw [zsmul_eq_mul] at h
    linear_combination -h
  have hfit' : (Background.plane p.r).fits p := by
    refine ⟨Or.inr ⟨rfl, rfl, hrpos⟩, ?_, fun _ => rfl⟩
    change IsConnected (univ : Set ℂ)
    exact isConnected_univ
  have hind : ∀ α β : ℝ, IndependentOver P H (fun x => ![S α (H x), S β (H x)]) := by
    intro α β
    have hG : Measurable (fun g : PlaneField => ![S α g, S β g]) := by
      refine measurable_pi_iff.2 fun i => ?_
      fin_cases i
      · exact hS α
      · exact hS β
    exact N34_3.independentOver_of_ae_comp hHlaw.1 hG (ae_of_all _ fun x => rfl)
  have e0 := sample_eq_addIndex hF hturn (red α).2 h0 (hSs (toIcoMod h2π 0 α))
  have e1 := sample_eq_addIndex hF hturn (red β).2 h1 (hSs (toIcoMod h2π 0 β))
  have can := ae_interlace (p := p) hp hk4 hdiv hfit' hP hHlaw hSs hind (red α).1 (red β).1
  filter_upwards [can, e0, e1] with x hx ⟨n0, hn0⟩ ⟨n1, hn1⟩
  rw [addIndex_cancel _ _ _ _ hn0, addIndex_cancel _ _ _ _ hn1]
  exact ⟨hx.1.addIndex _, hx.2.1.addIndex _, hx.2.2.addIndex _ _⟩

/-- The lifts of two rays from one seed are two towers, and they interlace. -/
theorem towers {z : ℂ} {α β : ℝ} (hk : flowing k) (hfit : b.fits (.flow k 0 0))
    (hu : b.U = ⊤) (hP : IsProbabilityMeasure P) {h : Ω → Fld b.U} (hh : HasLawOn P h b.law)
    {X Y : Ω → Ray} (hX : RaySample b (.flow k 0 0) P z α h X)
    (hY : RaySample b (.flow k 0 0) P z β h Y) :
    ∀ᵐ x ∂P, Tower (fun i t => deck i (Ray.logPath ⊤ (X x) t)) ∧
      Tower (fun i t => deck i (Ray.logPath ⊤ (Y x) t)) ∧
      ∃ j : ℤ, Up (fun t => deck 0 (Ray.logPath ⊤ (Y x) t))
          (fun t => deck j (Ray.logPath ⊤ (X x) t)) ∧
        Up (fun t => deck j (Ray.logPath ⊤ (X x) t))
          (fun t => deck 1 (Ray.logPath ⊤ (Y x) t)) := by
  filter_upwards [ae_two_rays hk hfit hu hP hh hX hY] with x hx
  exact ⟨hx.1.tower, hx.2.1.tower, hx.2.2⟩

/-! ### Tameness -/

theorem tame_of_lines {γ : Ray} (hγ : Lines γ) (z : ℂ) (k α : ℝ) :
    Tame (Passage.ray ⊤ z γ k α) := by
  set p := Seed.flow k 0 0 with hpdef
  have ha : around (⊤ : Window) z = ⊤ := by
    unfold around
    exact if_pos rfl
  have e : Passage.ray ⊤ z γ k α = (Passage.logLine ⊤ γ p α 0).project z := by
    unfold Passage.ray Passage.fromRay
    rw [ha]
  have hI : (Passage.logLine ⊤ γ p α 0).I = univ := eq_univ_of_forall hγ.1
  have hl : ProperLine (Passage.logLine ⊤ γ p α 0).pos := hγ.2 0
  rw [e]
  refine ⟨hI, ?_, ?_, ?_⟩
  · exact (Complex.continuous_exp.comp hl.cont).add continuous_const
  · exact fun s => project_localArc_of_logSecants hI hl rfl z s
  · have h1 : Tendsto (fun t => Real.exp (((Passage.logLine ⊤ γ p α 0).pos t).re) + -‖z‖)
        atTop atTop :=
      tendsto_atTop_add_const_right _ _ (Real.tendsto_exp_atTop.comp hl.hi)
    refine tendsto_atTop_mono (fun t => ?_) h1
    change _ ≤ ‖Complex.exp ((Passage.logLine ⊤ γ p α 0).pos t) + z‖
    rw [← Complex.norm_exp]
    have := norm_sub_norm_le (Complex.exp ((Passage.logLine ⊤ γ p α 0).pos t)) (-z)
    rwa [norm_neg, sub_neg_eq_add, sub_eq_add_neg] at this

/-- Every ray of a sample is a tame passage. -/
theorem ae_tame {z : ℂ} {α : ℝ} (hk : flowing k) (hfit : b.fits (.flow k 0 0))
    (hu : b.U = ⊤) (hP : IsProbabilityMeasure P) {h : Ω → Fld b.U} (hh : HasLawOn P h b.law)
    {X : Ω → Ray} (hX : RaySample b (.flow k 0 0) P z α h X) :
    ∀ᵐ x ∂P, Tame (Passage.ray ⊤ z (X x) k α) := by
  filter_upwards [ae_two_rays hk hfit hu hP hh hX hX] with x hx
  exact tame_of_lines hx.1 z k α

/-! ### A second sample -/

/-- A second sample from the same seed at another angle. -/
theorem aux_sample {z : ℂ} {α : ℝ} (β : ℝ) (hk : flowing k) (hfit : b.fits (.flow k 0 0))
    (hu : b.U = ⊤) (hP : IsProbabilityMeasure P) {h : Ω → Fld b.U} (hh : HasLawOn P h b.law)
    {X : Ω → Ray} (hX : RaySample b (.flow k 0 0) P z α h X) :
    ∃ Y : Ω → Ray, RaySample b (.flow k 0 0) P z β h Y := by
  haveI := hP
  obtain ⟨p, hpdef⟩ : ∃ p : Seed, Seed.flow k 0 0 = p := ⟨_, rfl⟩
  have hp : p.good := hpdef ▸ PlaneTurn.flow_good hk
  have hrpos : 0 < p.r := N21_2.seed_r_pos hp
  have hb := flow_plane hk hfit hu
  rw [hpdef] at hb hfit hX ⊢
  subst hb
  obtain ⟨F, hF⟩ : ∃ F, PlaneVersion p F := by
    have h28 := n28_3 k 0 0 hk (by have := N28_4.chi_pos28 hk; linarith)
    exact hpdef ▸ h28.2.2.2.1
  obtain ⟨g, hg⟩ : ∃ g : Ω → PlaneField, g = fun x => moveField ⊤ z 0 (h x) := ⟨_, rfl⟩
  have hgm : AEMeasurable g P := by
    rw [hg]
    exact (N25_1.measurable_moveField (U := ⊤) (V := ⊤) z 0 fun _ _ => trivial
      ).comp_aemeasurable hh.1
  obtain ⟨ν, hν⟩ : ∃ ν : Measure PlaneField, ν = P.map g := ⟨_, rfl⟩
  have hgν : HasLawOn P g ν := ⟨hgm, hν.symm⟩
  have hsl := hX.2.2
  have hU : (Background.plane p.r).U = ⊤ := rfl
  simp only [hU, ite_true] at hsl
  obtain ⟨e, hlaw, -⟩ := hsl
  let Z : Ω → WPField p.r := fun x => reduceField p.r (moveField ⊤ z (α * p.σ) (h x))
  have hZm : AEMeasurable Z P := hlaw.1.snd
  have hZlaw : P.map Z = wpField p.r := by
    have h1 : (P.map (fun x => (e x, Z x))).map Prod.snd = P.map Z :=
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hlaw.1
    rw [← h1, show P.map (fun x => (e x, Z x)) = entrance p from hlaw.2,
      N24_5.map_snd_entrance hp]
  have hmod : ∀ θ : ℝ, ν.map (fun g => reduceField p.r (shift g (θ * p.σ))) =
      (entrance p).map Prod.snd := by
    intro θ
    have hr2 := N29_1.measurable_modField_raise hrpos ((θ - α) * p.σ)
    have hm : Measurable fun g : PlaneField => reduceField p.r (shift g (θ * p.σ)) :=
      (N21_2.measurable_reduce p.r).comp (N25_2.measurable_add_fld _)
    have hQ : ∀ x, reduceField p.r (shift (g x) (θ * p.σ)) = (Z x).raise ((θ - α) * p.σ) := by
      intro x
      change _ = (reduceField p.r (moveField ⊤ z (α * p.σ) (h x))).raise ((θ - α) * p.σ)
      rw [N29_1.modField_raise_reduce hrpos, hg]
      have h1 := PlaneTurn.moveField_add z 0 (θ * p.σ) (h x)
      have h2 := PlaneTurn.moveField_add z (α * p.σ) ((θ - α) * p.σ) (h x)
      rw [zero_add] at h1
      rw [show α * p.σ + (θ - α) * p.σ = θ * p.σ by ring] at h2
      exact congrArg (reduceField p.r) (h1.symm.trans h2)
    rw [hν, AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hgm,
      show (fun g => reduceField p.r (shift g (θ * p.σ))) ∘ g =
        (fun W : WPField p.r => W.raise ((θ - α) * p.σ)) ∘ Z from funext hQ,
      ← AEMeasurable.map_map_of_aemeasurable hr2.aemeasurable hZm, hZlaw,
      N29_1.wpField_map_raise hp, N24_5.map_snd_entrance hp]
  have hentrance : ∀ᵐ y ∂entrance p,
      y.1.generated ∧ Continuous y.1.X ∧ ∃ i : ℤ, (y.1.addIndex i).aligned p y.2.rep := by
    have h1 : ∀ᵐ a ∂((entrance p).map Prod.fst), a.generated ∧ Continuous a.X := by
      rw [N24_5.map_fst_entrance hp]
      exact (N24_5.planeLaw_rayLaw hp).2.1.mono fun a ha => ⟨ha.1, ha.2.1⟩
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1, N28_3.ae_entrance_aligned hp]
      with y hy hal
    exact ⟨hy.1, hy.2, hal⟩
  obtain ⟨S, -, hSs⟩ := N29_2.exists_plane_samples_of_entrance_index hp hF ν hmod hentrance
  have hs := raySample_comp (g := id) (S := S β) hgν (hSs β)
  obtain ⟨-, hγ, hrest⟩ := hs
  refine ⟨fun x => S β (g x), ?_, hγ, ?_⟩
  · change z ∈ (univ : Set ℂ)
    exact mem_univ z
  have hm : ∀ x, moveField ⊤ 0 (β * p.σ) (g x) = moveField ⊤ z (β * p.σ) (h x) := by
    intro x
    rw [hg]
    change moveField ⊤ 0 (β * p.σ) (moveField ⊤ z 0 (h x)) = _
    rw [N34_3.moveField_zero_eq_shift]
    have h1 := PlaneTurn.moveField_add z 0 (β * p.σ) (h x)
    rw [zero_add] at h1
    exact h1.symm
  simp only [hU, ite_true, id_eq] at hrest ⊢
  obtain ⟨e', h1, h2⟩ := hrest
  refine ⟨e', ?_, h2.mono fun x hx => ?_⟩
  · have hfun : (fun x => (e' x, reduceField p.r (moveField ⊤ 0 (β * p.σ) (g x)))) =
        fun x => (e' x, reduceField p.r (moveField ⊤ z (β * p.σ) (h x))) :=
      funext fun x => Prod.ext rfl (congrArg (reduceField p.r) (hm x))
    exact hfun ▸ h1
  · obtain ⟨i, hi, hγi⟩ := hx
    exact ⟨i, hm x ▸ hi, hγi⟩

/-! ### The lift of a ray from another seed -/

/-- A ray from another seed misses `z`, so it has a continuous lift about `z`. -/
theorem lift_path {z w : ℂ} {α : ℝ} (hzw : z ≠ w) (hk : flowing k) (hfit : b.fits (.flow k 0 0))
    (hu : b.U = ⊤) (hP : IsProbabilityMeasure P) {h : Ω → Fld b.U} (hh : HasLawOn P h b.law)
    {Y : Ω → Ray} (hY : RaySample b (.flow k 0 0) P w α h Y) :
    ∀ᵐ x ∂P, ∃ q : ℝ → ℂ, Continuous q ∧
      ∀ t, Complex.exp (q t) + z = (Passage.ray ⊤ w (Y x) k α).pos t := by
  haveI := hP
  have htwo := ae_two_rays hk hfit hu hP hh hY hY
  obtain ⟨p, hpdef⟩ : ∃ p : Seed, Seed.flow k 0 0 = p := ⟨_, rfl⟩
  have hpq : p.q < 4 := hpdef ▸ hk.2
  have hpg : p.good := hpdef ▸ PlaneTurn.flow_good hk
  have hb := flow_plane hk hfit hu
  rw [hpdef] at hb hfit hY
  subst hb
  have hp : p.good := hpg
  have hk4 : p.q < 4 := hpq
  have hfacts := IGBlueprint.Lib.N28_2.ae_line_facts hp hk4 hfit hY
  have hsl := hY.2.2
  have hU : (Background.plane p.r).U = ⊤ := rfl
  simp only [hU, ite_true] at hsl
  obtain ⟨e, hlaw, hae⟩ := hsl
  have hmiss : ∀ᵐ x ∂P, z - w ∉ range (e x).η := by
    have h1 : ∀ᵐ y ∂entrance p, z - w ∉ range y.1.η := by
      have h2 := N28_4.polarity p hp hk4 (sub_ne_zero.2 hzw)
      rw [← N24_5.map_fst_entrance hp] at h2
      exact ae_of_ae_map measurable_fst.aemeasurable h2
    have h3 : ∀ᵐ x ∂P, z - w ∉ range (e x, reduceField p.r (moveField ⊤ w (α * p.σ) (h x))).1.η := by
      rw [← hlaw.2] at h1
      exact ae_of_ae_map hlaw.1 h1
    exact h3
  filter_upwards [htwo, hfacts, hae, hmiss] with x hx hf hxi hm
  obtain ⟨i, _, hi⟩ := hxi
  have ha : around (Background.plane p.r).U w = ⊤ := by
    unfold around
    exact if_pos rfl
  have haw : around (⊤ : Window) w = ⊤ := ha
  rw [ha] at hf
  have hcont : Continuous (Ray.logPath ⊤ (Y x)) := by
    have h := (hx.1.2 0).cont
    have e0 : lifts (Y x) 0 = Ray.logPath ⊤ (Y x) := funext fun t => deck_zero _
    rwa [e0] at h
  have hne : ∀ t, Complex.exp (Ray.logPath ⊤ (Y x) t) - (z - w) ≠ 0 := by
    intro t h0
    rw [sub_eq_zero] at h0
    have h1 := hf.2.1 t (hx.1.1 t)
    refine hm ?_
    rw [← h0, h1]
    unfold Ray.atClock
    rw [hi]
    exact ⟨_, rfl⟩
  obtain ⟨q, hq, hqe⟩ := N27_5.exists_continuous_log
    (fun t => Complex.exp (Ray.logPath ⊤ (Y x) t) - (z - w))
    ((Complex.continuous_exp.comp hcont).sub continuous_const) hne
  refine ⟨q, hq, fun t => ?_⟩
  change _ = Complex.exp (deck 0 (Ray.logPath (around ⊤ w) (Y x) t)) + w
  rw [haw, deck_zero, hqe t]
  ring

end IGBlueprint.Lib.N29_11
