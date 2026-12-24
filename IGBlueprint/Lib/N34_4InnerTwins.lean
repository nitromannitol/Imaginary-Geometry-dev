import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N26_1FinPast
import IGBlueprint.Lib.N27_1CapChart
import IGBlueprint.Lib.N28_4FinFld
import IGBlueprint.Lib.N28_4FinWin
import IGBlueprint.Lib.N29_11FinPlane
import IGBlueprint.Lib.N31_7FinDefs
import IGBlueprint.Lib.N32_2FinGap

/-! Node 34.4: two samples whose fields agree on a window, up to a multiple of the period. If their
flow lines from one dyadic point run through the same points up to a time at which they are in the
window, they do so a little longer.

Just before that time the line passes its point only once, and a line from a dyadic point merges
with it there, inside the window (`Fork`). That line is read from the field in a smaller window, so
it is the same in both samples until it leaves it. Both lines from the first point follow it. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N32_1Fin (World pth rays)
open IGBlueprint.Lib.N29_11Fin (line)
open IGBlueprint.Lib.N31_7Fin (Fork Sim)
open IGBlueprint.Lib.N31_2Fin (dy)

variable {k : ℝ} {hk : flowing k} {hG : PlaneGraph (sd k)} {F : WPField (sd k).r → PlaneRay}
  {S : Set ℂ} {e e' : ℂ → PlaneRay} {h₁ h₂ : PlaneField}

/-- **The times at which a line passes its point only once are dense.** -/
theorem exists_sim_time (W : World k e e' S) {v : ℂ} (hv : v ∈ S) {p q : ℝ} (hpq : p < q) :
    ∃ t ∈ Ioo p q, Sim (pth e v) t := by
  have H := W.hub hv
  have hx := W.ridge hv
  let N : ℤ → Set ℝ := fun m =>
    if m = 0 then ∅ else line (e v) 0 ⁻¹' range (line (e v) m)
  obtain ⟨t, ht, htN⟩ := N31_7Fin.exists_off (N := N) (fun m => by
    simp only [N]
    split_ifs
    · exact isClosed_empty
    · exact (N32_1Fin.closed_line H.nice _).preimage (N29_11Fin.properLine H.nice 0).cont) hpq
    (fun m p' q' _ hpq' _ hsub => by
      simp only [N] at hsub
      split_ifs at hsub with h0
      · exact hsub ⟨le_rfl, hpq'.le⟩
      · exact N31_6Fin.no_run H (Ne.symm h0) hpq' (image_subset_iff.2 hsub))
  refine ⟨t, ht, N31_7Fin.sim_of_once hx (N32_2Fin.pth_ne W hv t) fun r hr he => ?_⟩
  have h1 : Complex.exp (line (e v) 0 r) = Complex.exp (line (e v) 0 t) := by
    have h2 := congrFun (N29_11Fin.prj_line H.nice 0 v) r
    have h3 := congrFun (N29_11Fin.prj_line H.nice 0 v) t
    exact add_right_cancel (b := v) (h2.trans (he.trans h3.symm))
  obtain ⟨n, hn⟩ := N31_6Fin.exists_turn h1.symm
  have h2 : line (e v) 0 t = line (e v) n r := by rw [hn, ← N31_6Fin.line_turn, zero_add]
  by_cases h0 : n = 0
  · rw [h0] at h2
    exact hr ((N29_11Fin.properLine H.nice 0).inj h2.symm)
  · refine htN n ?_
    simp only [N, h0, ite_false]
    exact ⟨r, h2.symm⟩

/-- Two continuous clocks which start together and run through the same points of a locally simple
path are equal. -/
theorem clock_unique {τ₁ τ₂ : ℝ → ℝ} {Y : ℝ → ℂ} (hY : ∀ s, N28_2Fin.LocArc Y s) {a b : ℝ}
    (c1 : ContinuousOn τ₁ (Icc a b)) (c2 : ContinuousOn τ₂ (Icc a b)) (h0 : τ₁ a = τ₂ a)
    (h : ∀ r ∈ Icc a b, Y (τ₁ r) = Y (τ₂ r)) : EqOn τ₁ τ₂ (Icc a b) := by
  intro r hr
  have : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  have d1 := continuousOn_iff_continuous_domRestrict.1 c1
  have d2 := continuousOn_iff_continuous_domRestrict.1 c2
  let E : Set (Icc a b) := {p | (Icc a b).domRestrict τ₁ p = (Icc a b).domRestrict τ₂ p}
  have hc : IsClosed E := isClosed_eq d1 d2
  have ho : IsOpen E := by
    refine isOpen_iff_mem_nhds.2 fun p (hp : τ₁ p = τ₂ p) => ?_
    obtain ⟨d, hd, -, hi⟩ := hY (τ₁ p)
    have hn : Icc (τ₁ p - d) (τ₁ p + d) ∈ 𝓝 (τ₁ p) := Icc_mem_nhds (by linarith) (by linarith)
    have m1 := (d1.tendsto p).eventually hn
    have m2 := (d2.tendsto p).eventually (show Icc (τ₁ p - d) (τ₁ p + d) ∈ 𝓝 (τ₂ p) from hp ▸ hn)
    filter_upwards [m1, m2] with q q1 q2
    exact hi q1 q2 (h q q.2)
  have hne : E.Nonempty := ⟨⟨a, le_rfl, hr.1.trans hr.2⟩, h0⟩
  have hE : E = univ := IsClopen.eq_univ ⟨hc, ho⟩ hne
  have : (⟨r, hr⟩ : Icc a b) ∈ E := hE ▸ mem_univ _
  exact this

/-- **The line from a seed is read from the field near the line.** If two fields agree on a window,
up to a multiple of the period, then up to any time until which the first line has stayed in the
window the second line is the first one. -/
theorem rays_eq_of_window (hk : flowing k)
    (read₁ : ∀ a b, Pr (cw a) (cw b) → ∀ u ∈ S,
      lg hk hG (cw a) (cw b) ((nf (sd k).r u (π/2 * (sd k).σ) h₁).part (cw b)) =
        (rays F (π/2) h₁ u).exitPath (cw a))
    (read₂ : ∀ a b, Pr (cw a) (cw b) → ∀ u ∈ S,
      lg hk hG (cw a) (cw b) ((nf (sd k).r u (π/2 * (sd k).σ) h₂).part (cw b)) =
        (rays F (π/2) h₂ u).exitPath (cw a))
    {W : Window} (hW : ∃ n : ℤ, restrictField W h₂ = shift (restrictField W h₁) (n * period k))
    {u : ℂ} (hu : u ∈ S) (huW : u ∈ points W)
    (N₁ : Nice (rays F (π/2) h₁ u)) (N₂ : Nice (rays F (π/2) h₂ u))
    (R : Ridge (pth (rays F (π/2) h₁) u) u) {T : ℝ}
    (hT : ∀ r ≤ T, pth (rays F (π/2) h₁) u r ∈ points W) :
    ∀ r ≤ T, pth (rays F (π/2) h₂) u r = pth (rays F (π/2) h₁) u r := by
  set E₁ := rays F (π/2) h₁ u with hE₁
  set E₂ := rays F (π/2) h₂ u with hE₂
  have hpth : ∀ r, pth (rays F (π/2) h₁) u r = E₁.η r + u := fun r => rfl
  have hηc : Continuous E₁.η := N₁.cont
  have hη0 : Tendsto E₁.η atBot (𝓝 0) := by
    have := R.bot.sub_const u
    rw [sub_self] at this
    exact this.congr fun r => by rw [hpth, add_sub_cancel_right]
  -- the past of the line, seen from the seed
  set K : Set ℂ := closure (E₁.η '' Iic T) with hK
  have hsub : K ⊆ insert 0 (E₁.η '' Iic T) := by
    intro z hz
    by_cases h0 : z = 0
    · exact Or.inl h0
    refine Or.inr ?_
    have hd : 0 < dist z 0 / 2 := by have := dist_pos.2 h0; positivity
    obtain ⟨M, hM⟩ := eventually_atBot.1 (hη0.eventually (ball_mem_nhds 0 hd))
    have h1 : E₁.η '' Iic T ⊆ ball 0 (dist z 0 / 2) ∪ E₁.η '' Icc M T := by
      rintro _ ⟨r, hr, rfl⟩
      rcases le_total r M with h | h
      · exact Or.inl (hM r h)
      · exact Or.inr ⟨r, ⟨h, hr⟩, rfl⟩
    have h2 := closure_mono h1 hz
    rw [closure_union, (isCompact_Icc.image hηc).isClosed.closure_eq] at h2
    rcases h2 with h2 | h2
    · have h3 := closure_ball_subset_closedBall h2
      rw [mem_closedBall] at h3
      exact absurd h3 (by linarith)
    · exact image_mono Icc_subset_Iic_self h2
  have hbd : Bornology.IsBounded K := by
    refine Bornology.IsBounded.closure ?_
    obtain ⟨M, hM⟩ := eventually_atBot.1 (hη0.eventually (ball_mem_nhds 0 one_pos))
    refine ((isBounded_ball (x := (0 : ℂ)) (r := 1)).union
      ((isCompact_Icc (a := M) (b := T)).image hηc).isBounded).subset ?_
    rintro _ ⟨r, hr, rfl⟩
    rcases le_total r M with h | h
    · exact Or.inl (hM r h)
    · exact Or.inr ⟨r, ⟨h, hr⟩, rfl⟩
  have hKc : IsCompact K := Metric.isCompact_of_isClosed_isBounded isClosed_closure hbd
  have hKn : IsConnected K :=
    ((show IsConnected (Iic T) from ⟨nonempty_Iic, isPreconnected_Iic⟩).image _
      hηc.continuousOn).closure
  have h0K : (0 : ℂ) ∈ K :=
    mem_closure_of_tendsto hη0 ((eventually_le_atBot T).mono fun r hr => ⟨r, hr, rfl⟩)
  set O : Set ℂ := (fun z => z + u) ⁻¹' points W with hO
  have hOo : IsOpen O := W.2.preimage (continuous_add_const u)
  have hKO : K ⊆ O := by
    intro z hz
    rcases hsub hz with rfl | ⟨r, hr, rfl⟩
    · show (0 : ℂ) + u ∈ points W
      rwa [zero_add]
    · show E₁.η r + u ∈ points W
      rw [← hpth]
      exact hT r hr
  obtain ⟨b, hKb, hbc, hbO⟩ := exists_cw hKc hKn hOo hKO
  obtain ⟨a, hKa, hac, hab⟩ := exists_cw hKc hKn (cw b).2 hKb
  have hpr : Pr (cw a) (cw b) :=
    ⟨hKa h0K, hac, hbc, ⟨compact_cw a, hab⟩, compact_cw b⟩
  -- the field read by the line is the same
  have hr : 0 < (sd k).r := by
    rw [N29_11Fin.sd_r hk]
    exact mul_pos (by positivity) (chi_pos' hk)
  have hpart : (nf (sd k).r u (π/2 * (sd k).σ) h₂).part (cw b) =
      (nf (sd k).r u (π/2 * (sd k).σ) h₁).part (cw b) := by
    obtain ⟨n, hn⟩ := hW
    have hf : DifferentiableOn ℂ (fun w : ℂ => w + u) (points (cw b)) :=
      (differentiable_id.add_const u).differentiableOn
    have hfi : InjOn (fun w : ℂ => w + u) (points (cw b)) := (add_left_injective u).injOn
    have hm : MapsTo (fun w : ℂ => w + u) (points (cw b)) (points W) := fun z hz =>
      hbO (subset_closure hz)
    have key : ∀ h : PlaneField,
        restrictField (cw b) (moveField ⊤ u (π/2 * (sd k).σ) h) =
          pullAdd (cw b) (fun w => w + u) (fun _ => π/2 * (sd k).σ) (restrictField W h) := by
      intro h
      unfold moveField
      rw [N21_2.restrictField_pullAdd (U := ⊤) (V := ⊤) (f := fun w : ℂ => w + u) le_top
          (differentiable_id.add_const u).differentiableOn (add_left_injective u).injOn
          (fun _ _ => trivial) continuousOn_const h,
        N27_1.pullAdd_restrict_input le_top hf hfi hm continuousOn_const h]
    rw [part_nf hr, part_nf hr, key, key, hn,
      N21_2.pullAdd_shift_window hf hfi hm continuousOn_const,
      show (n : ℝ) * period k = (n : ℝ) * (sd k).r from by rw [N29_11Fin.sd_r hk]; rfl,
      N28_4Fin.reduce_shift_int]
  have hpath : E₁.exitPath (cw a) = E₂.exitPath (cw a) := by
    rw [hE₁, hE₂, ← read₁ a b hpr u hu, ← read₂ a b hpr u hu, hpart]
  have hT₁ : T ≤ E₁.exitTime (cw a) := by
    have hne : {s | E₁.η s ∉ points (cw a)}.Nonempty :=
      ⟨_, (N₁.full.lv (cw a) (hKa h0K) (compact_cw a)).1⟩
    refine le_csInf hne fun s hs => ?_
    by_contra hcon
    exact hs (hKa (subset_closure ⟨s, (not_le.1 hcon).le, rfl⟩))
  obtain ⟨hTT, n, hsame⟩ := N26_1Fin.past_unique N₁.full.st.1 N₂.full.st.1
    (N₁.full.can.2 _).1 (N₂.full.can.2 _).1 (N₁.full.can.2 _).2 (N₂.full.can.2 _).2 hpath
  intro r hrT
  show E₂.η r + u = E₁.η r + u
  rw [show E₁.η r = E₂.η r from hsame.η (hrT.trans hT₁)]

/-- **B2 of node 34.4: between contacts.** Two samples whose fields agree on the window, up to a
multiple of the period, and whose lines from a dyadic point run through the same points up to a
time at which they are in the window, do so a little longer. -/
theorem inner_twins_of (hk : flowing k)
    (A₁ : World k (rays F (π/2) h₁) (rays F (-π/2) h₁) S)
    (A₂ : World k (rays F (π/2) h₂) (rays F (-π/2) h₂) S)
    (fork : ∀ u ∈ S, Fork (pth (rays F (π/2) h₁) u) (pth (rays F (π/2) h₁)))
    (read₁ : ∀ a b, Pr (cw a) (cw b) → ∀ u ∈ S,
      lg hk hG (cw a) (cw b) ((nf (sd k).r u (π/2 * (sd k).σ) h₁).part (cw b)) =
        (rays F (π/2) h₁ u).exitPath (cw a))
    (read₂ : ∀ a b, Pr (cw a) (cw b) → ∀ u ∈ S,
      lg hk hG (cw a) (cw b) ((nf (sd k).r u (π/2 * (sd k).σ) h₂).part (cw b)) =
        (rays F (π/2) h₂ u).exitPath (cw a))
    (hS : dyadicSeeds ⊤ ⊆ S)
    {W : Window} (hW : ∃ n : ℤ, restrictField W h₂ = shift (restrictField W h₁) (n * period k))
    {u : ℂ} (hu : u ∈ S) {s t : ℝ}
    (hp : ∃ σ : Iic s ≃o Iic t, ∀ r : Iic s,
      pth (rays F (π/2) h₂) u (σ r) = pth (rays F (π/2) h₁) u r)
    (hs : pth (rays F (π/2) h₁) u s ∈ points W) :
    ∃ s' > s, ∃ t' > t, ∃ τ : Iic s' ≃o Iic t', ∀ r : Iic s',
      pth (rays F (π/2) h₂) u (τ r) = pth (rays F (π/2) h₁) u r := by
  obtain ⟨σ, hσ⟩ := hp
  set x := pth (rays F (π/2) h₁) u with hx
  set y := pth (rays F (π/2) h₂) u with hy
  have Rx : Ridge x u := A₁.ridge hu
  have Ry : Ridge y u := A₂.ridge hu
  -- the line is in the window near `s`
  obtain ⟨d₀, hd₀, hd₀W⟩ := Metric.mem_nhds_iff.1
    (Rx.cont.continuousAt.preimage_mem_nhds (W.2.mem_nhds hs))
  have hnear : ∀ q, s - d₀ < q → q < s + d₀ → x q ∈ points W := fun q h1 h2 =>
    hd₀W (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  obtain ⟨r₀, hr₀, hsim⟩ := exists_sim_time A₁ hu (p := s - d₀ / 2) (q := s) (by linarith)
  obtain ⟨d, hd, hds, hdd⟩ : ∃ d > 0, d ≤ s - r₀ ∧ d ≤ d₀ / 2 :=
    ⟨min (s - r₀) (d₀ / 2), lt_min (by linarith [hr₀.2]) (by linarith), min_le_left _ _,
      min_le_right _ _⟩
  -- a line from a dyadic point merges with it there, inside the window
  obtain ⟨f, hf⟩ := exists_flat (Rx.arc r₀)
  obtain ⟨ρ, hρ, hρW⟩ := Metric.isOpen_iff.1 W.2 (x r₀)
    (hnear r₀ (by linarith [hr₀.1]) (by linarith [hr₀.2]))
  have hnb : ball (x r₀) ρ ∩ (closure (x '' (Ioo (r₀ - d) (r₀ + d))ᶜ))ᶜ ∈ 𝓝 (x r₀) :=
    inter_mem (ball_mem_nhds _ hρ)
      (isClosed_closure.isOpen_compl.mem_nhds
        (hsim _ (Ioo_mem_nhds (by linarith) (by linarith))))
  obtain ⟨v, hv, hvO, -, s', t', hm, hpast⟩ := fork u hu r₀ hsim f hf _ hnb .right
  have hvS : v ∈ S := hS hv
  set z := pth (rays F (π/2) h₁) v with hz
  obtain ⟨g, hg⟩ := id hm
  have hs' : s' ∈ Ioo (r₀ - d) (r₀ + d) := by
    by_contra hcon
    have h1 := (hpast t' le_rfl).2
    rw [← hm.pos] at h1
    exact h1 (subset_closure ⟨s', hcon, rfl⟩)
  have hs's : s' < s := by linarith [hs'.2]
  have hs'd : s - d₀ < s' := by linarith [hs'.1, hr₀.1]
  set s₁ := s + d₀ / 2 with hs₁
  set r₁ := (s' + s) / 2 with hr₁
  have h1r : s' < r₁ := by rw [hr₁]; linarith
  have h2r : r₁ < s := by rw [hr₁]; linarith
  have hss₁ : s < s₁ := by rw [hs₁]; linarith
  -- the clock of the merging
  set γ : ℝ → ℝ := fun r => (g ⟨max r s', (mem_Ici.2 (le_max_right _ _))⟩ : ℝ) with hγ
  have γc : Continuous γ := continuous_subtype_val.comp
    (g.continuous.comp ((continuous_id.max continuous_const).subtype_mk _))
  have γm : StrictMonoOn γ (Ici s') := fun p hp q hq hpq => by
    refine g.strictMono (show (⟨max p s', _⟩ : Ici s') < ⟨max q s', _⟩ from ?_)
    show max p s' < max q s'
    rwa [max_eq_left (mem_Ici.1 hp), max_eq_left (mem_Ici.1 hq)]
  have γpos : ∀ r, s' ≤ r → z (γ r) = x r := fun r hr => by
    have h := hg ⟨r, hr⟩
    have e1 : (⟨max r s', (mem_Ici.2 (le_max_right _ _))⟩ : Ici s') = ⟨r, hr⟩ :=
      Subtype.ext (max_eq_left hr)
    simp only [hγ, e1]
    exact h
  set T := γ s₁ with hT
  have hzW : ∀ r ≤ T, z r ∈ points W := by
    intro r hr
    rcases le_or_gt r t' with h | h
    · exact hρW (hpast r h).1
    have hrt : r ∈ Ici t' := h.le
    set q : Ici s' := g.symm ⟨r, hrt⟩ with hq
    have hgq : (g q : ℝ) = r := by rw [hq, g.apply_symm_apply]
    have hγq : γ q = r := by
      have e1 : (⟨max (q : ℝ) s', (mem_Ici.2 (le_max_right _ _))⟩ : Ici s') = q :=
        Subtype.ext (max_eq_left (mem_Ici.1 q.2))
      simp only [hγ, e1, hgq]
    have hqs : (q : ℝ) ≤ s₁ := by
      by_contra hcon
      have := γm (show s₁ ∈ Ici s' from (hs's.trans hss₁).le) q.2 (not_le.1 hcon)
      rw [hγq] at this
      exact absurd hr (not_le.2 this)
    rw [← hγq, γpos _ (mem_Ici.1 q.2)]
    refine hnear _ (hs'd.trans_le (mem_Ici.1 q.2)) (hqs.trans_lt ?_)
    rw [hs₁]; linarith
  -- that line is the same in the second sample
  have hvW : v ∈ points W := hρW hvO.1
  have hsame : ∀ r ≤ T, pth (rays F (π/2) h₂) v r = z r :=
    rays_eq_of_window hk read₁ read₂ hW hvS hvW (A₁.nL v hvS) (A₂.nL v hvS) (A₁.ridge hvS) hzW
  set w := pth (rays F (π/2) h₂) v with hw
  have Rw : Ridge w v := A₂.ridge hvS
  -- the old clock
  set σf : ℝ → ℝ := fun r => (σ ⟨min r s, (mem_Iic.2 (min_le_right _ _))⟩ : ℝ) with hσf
  have σc : Continuous σf := continuous_subtype_val.comp
    (σ.continuous.comp ((continuous_id.min continuous_const).subtype_mk _))
  have σm : StrictMonoOn σf (Iic s) := fun p hp q hq hpq => by
    refine σ.strictMono (show (⟨min p s, _⟩ : Iic s) < ⟨min q s, _⟩ from ?_)
    show min p s < min q s
    rwa [min_eq_left (mem_Iic.1 hp), min_eq_left (mem_Iic.1 hq)]
  have σpos : ∀ r, r ≤ s → y (σf r) = x r := fun r hr => by
    have e1 : (⟨min r s, (mem_Iic.2 (min_le_right _ _))⟩ :
        Iic s) = ⟨r, hr⟩ := Subtype.ext (min_eq_left hr)
    simp only [hσf, e1]
    exact hσ ⟨r, hr⟩
  have σs : σf s = t := by
    have e1 : (⟨min s s, (mem_Iic.2 (min_le_right _ _))⟩ : Iic s) = ⟨s, self_mem_Iic⟩ :=
      Subtype.ext (min_self s)
    simp only [hσf, e1]
    refine le_antisymm (σ _).2 ?_
    have h := σ.monotone (show σ.symm ⟨t, self_mem_Iic⟩ ≤ ⟨s, self_mem_Iic⟩ from
      (σ.symm _).2)
    rwa [σ.apply_symm_apply] at h
  set σi : ℝ → ℝ := fun v' => (σ.symm ⟨min v' t, (mem_Iic.2 (min_le_right _ _))⟩ : ℝ) with hσi
  have σic : Continuous σi := continuous_subtype_val.comp
    (σ.symm.continuous.comp ((continuous_id.min continuous_const).subtype_mk _))
  have hinv : ∀ v' ≤ t, σi v' ≤ s ∧ σf (σi v') = v' := fun v' hv' => by
    have e1 : (⟨min v' t, (mem_Iic.2 (min_le_right _ _))⟩ :
        Iic t) = ⟨v', hv'⟩ := Subtype.ext (min_eq_left hv')
    have h1 : σi v' ≤ s := (σ.symm _).2
    refine ⟨h1, ?_⟩
    have e2 : (⟨min (σi v') s, (mem_Iic.2 (min_le_right _ _))⟩ : Iic s) = σ.symm ⟨v', hv'⟩ := by
      refine Subtype.ext ?_
      show min (σi v') s = _
      rw [min_eq_left h1]
      simp only [hσi, e1]
    simp only [hσf, e2, σ.apply_symm_apply]
  have σim : StrictMonoOn σi (Iic t) := fun p hp q hq hpq => by
    refine σ.symm.strictMono (show (⟨min p t, _⟩ : Iic t) < ⟨min q t, _⟩ from ?_)
    show min p t < min q t
    rwa [min_eq_left (mem_Iic.1 hp), min_eq_left (mem_Iic.1 hq)]
  have hσi_f : ∀ r ≤ s, σi (σf r) = r := fun r hr => by
    have h1 : σf r ≤ t := by rw [← σs]; exact σm.monotoneOn hr self_mem_Iic hr
    exact σm.injOn (hinv _ h1).1 hr (hinv _ h1).2
  have hγT : ∀ r, r ≤ s₁ → s' ≤ r → γ r ≤ T := fun r hr hr' =>
    γm.monotoneOn hr' (hs's.trans hss₁).le hr
  -- the two lines of the second sample share an arc, so they run together from there on
  set a := σf r₁ with ha
  have hat : a < t := by rw [← σs]; exact σm h2r.le self_mem_Iic h2r
  have hco : N28_2Fin.Co y w a (γ r₁) := by
    refine ⟨t, hat, fun v' => γ (σi v'), ?_, ?_⟩
    · simp only [ha, hσi_f r₁ h2r.le]
    have hrange : ∀ v' ∈ Icc a t, σi v' ∈ Icc r₁ s := fun v' hv' => by
      refine ⟨?_, (hinv v' hv'.2).1⟩
      rw [← hσi_f r₁ h2r.le]
      exact σim.monotoneOn hat.le hv'.2 hv'.1
    refine ⟨(γc.comp σic).continuousOn, fun p hp q hq hpq => ?_, fun v' hv' => ?_⟩
    · have m1 := hrange p hp
      have m2 := hrange q hq
      exact γm (h1r.le.trans m1.1) (h1r.le.trans m2.1) (σim hp.2 hq.2 hpq)
    · have m := hrange v' hv'
      rw [hsame _ (hγT _ (m.2.trans hss₁.le) (h1r.le.trans m.1)), γpos _ (h1r.le.trans m.1),
        ← σpos _ m.2, (hinv v' hv'.2).2]
  have hmat : Mat y w a (γ r₁) :=
    mat_of_co Ry Rw (fun p q hpq => (A₂.cL u hu v hvS p q hpq).keep) hco
  obtain ⟨m, hmpos⟩ := hmat
  -- the clock of the second sample after `r₁`
  have hγ1 : ∀ r, γ r₁ ≤ γ (max r r₁) := fun r =>
    γm.monotoneOn h1r.le (h1r.le.trans (le_max_right _ _)) (le_max_right _ _)
  set τ₂ : ℝ → ℝ := fun r => (m.symm ⟨γ (max r r₁), hγ1 r⟩ : ℝ) with hτ₂
  have τc : Continuous τ₂ := continuous_subtype_val.comp
    (m.symm.continuous.comp ((γc.comp (continuous_id.max continuous_const)).subtype_mk _))
  have τm : StrictMonoOn τ₂ (Ici r₁) := fun p hp q hq hpq => by
    refine m.symm.strictMono (show (⟨γ (max p r₁), _⟩ : Ici (γ r₁)) < ⟨γ (max q r₁), _⟩ from ?_)
    show γ (max p r₁) < γ (max q r₁)
    rw [max_eq_left (mem_Ici.1 hp), max_eq_left (mem_Ici.1 hq)]
    exact γm (h1r.le.trans hp) (h1r.le.trans hq) hpq
  have τ1 : τ₂ r₁ = a := by
    have e1 : (⟨γ (max r₁ r₁), hγ1 r₁⟩ : Ici (γ r₁)) = ⟨γ r₁, self_mem_Ici⟩ := by
      refine Subtype.ext ?_
      show γ (max r₁ r₁) = γ r₁
      rw [max_self]
    have h := iso_base m.symm
    simp only [hτ₂, e1]
    exact h
  have τpos : ∀ r, r₁ ≤ r → r ≤ s₁ → y (τ₂ r) = x r := fun r hr hr' => by
    have h := hmpos (m.symm ⟨γ (max r r₁), hγ1 r⟩)
    rw [m.apply_symm_apply] at h
    have h2 : γ (max r r₁) = γ r := by rw [max_eq_left hr]
    change w (γ (max r r₁)) = y (τ₂ r) at h
    rw [h2, hsame _ (hγT r hr' (h1r.le.trans hr)), γpos r (h1r.le.trans hr)] at h
    exact h.symm
  have τs : τ₂ s = t := by
    rw [← σs]
    refine (clock_unique (Y := y) Ry.arc σc.continuousOn τc.continuousOn
      (show σf r₁ = τ₂ r₁ from τ1.symm) (fun r hr => ?_) ⟨h2r.le, le_rfl⟩).symm
    rw [σpos r hr.2, τpos r hr.1 (hr.2.trans hss₁.le)]
  -- glue the two clocks
  set τ : ℝ → ℝ := fun r => if r ≤ r₁ then σf r else τ₂ r with hτ
  have τlow : ∀ r, r ≤ r₁ → τ r = σf r := fun r hr => ite_eq_left hr
  have τhigh : ∀ r, r₁ ≤ r → τ r = τ₂ r := fun r hr => by
    rcases eq_or_lt_of_le hr with rfl | h
    · rw [τlow _ le_rfl, τ1]
    · exact ite_eq_right (not_le.2 h)
  have τmono : StrictMono τ := by
    intro p q hpq
    rcases le_or_gt q r₁ with hq | hq
    · rw [τlow p (hpq.le.trans hq), τlow q hq]
      exact σm ((hpq.le.trans hq).trans h2r.le) (hq.trans h2r.le) hpq
    rcases le_or_gt p r₁ with hp | hp
    · rw [τlow p hp, τhigh q hq.le]
      calc σf p ≤ σf r₁ := σm.monotoneOn (hp.trans h2r.le) h2r.le hp
        _ = τ₂ r₁ := τ1.symm
        _ < τ₂ q := τm self_mem_Ici hq.le hq
    · rw [τhigh p hp.le, τhigh q hq.le]
      exact τm hp.le hq.le hpq
  have τt : τ s = t := by rw [τhigh s h2r.le, τs]
  set t₁ := τ s₁ with ht₁
  have hrange : ∀ r : Iic s₁, τ r ∈ Iic t₁ := fun r => τmono.monotone r.2
  set φ : Iic s₁ → Iic t₁ := fun r => ⟨τ r, hrange r⟩ with hφ
  have φm : StrictMono φ := fun p q hpq => τmono (show (p : ℝ) < q from hpq)
  have φs : Function.Surjective φ := by
    rintro ⟨v', hv'⟩
    rcases le_or_gt v' a with h | h
    · have h1 : v' ≤ t := h.trans hat.le
      have h2 := hinv v' h1
      have h3 : σi v' ≤ r₁ := by
        rw [← hσi_f r₁ h2r.le]
        exact σim.monotoneOn h1 hat.le h
      refine ⟨⟨σi v', h3.trans (h2r.le.trans hss₁.le)⟩, Subtype.ext ?_⟩
      show τ (σi v') = v'
      rw [τlow _ h3, h2.2]
    · have hmem : v' ∈ Ici a := h.le
      set p : Ici (γ r₁) := m ⟨v', hmem⟩ with hp
      have hpt : t' ≤ (p : ℝ) := by
        have h1 : γ s' ≤ γ r₁ := γm.monotoneOn self_mem_Ici h1r.le h1r.le
        have h2 : γ s' = t' := by
          have e1 : (⟨max s' s', (mem_Ici.2 (le_max_right _ _))⟩ : Ici s') = ⟨s', self_mem_Ici⟩ :=
            Subtype.ext (max_self s')
          simp only [hγ, e1]
          exact iso_base g
        exact h2 ▸ h1.trans (mem_Ici.1 p.2)
      set q : Ici s' := g.symm ⟨p, hpt⟩ with hq
      have hγq : γ q = p := by
        have e1 : (⟨max (q : ℝ) s', (mem_Ici.2 (le_max_right _ _))⟩ : Ici s') = q :=
          Subtype.ext (max_eq_left (mem_Ici.1 q.2))
        show (g ⟨max (q : ℝ) s', (mem_Ici.2 (le_max_right _ _))⟩ : ℝ) = p
        rw [e1, hq, g.apply_symm_apply]
      have hqr : r₁ ≤ (q : ℝ) := by
        by_contra hcon
        have := γm q.2 h1r.le (not_le.1 hcon)
        rw [hγq] at this
        exact absurd (mem_Ici.1 p.2) (not_le.2 this)
      have hτq : τ₂ q = v' := by
        have e1 : (⟨γ (max (q : ℝ) r₁), hγ1 q⟩ : Ici (γ r₁)) = p := by
          refine Subtype.ext ?_
          show γ (max (q : ℝ) r₁) = p
          rw [max_eq_left hqr, hγq]
        simp only [hτ₂, e1, hp, m.symm_apply_apply]
      have hqs : (q : ℝ) ≤ s₁ := by
        by_contra hcon
        have h1 := τmono (not_le.1 hcon)
        rw [τhigh _ hqr, hτq] at h1
        exact absurd hv' (not_le.2 h1)
      exact ⟨⟨q, hqs⟩, Subtype.ext ((τhigh _ hqr).trans hτq)⟩
  refine ⟨s₁, hss₁, t₁, ?_, StrictMono.orderIsoOfSurjective φ φm φs, fun r => ?_⟩
  · rw [← τt]; exact τmono hss₁
  show y (τ r) = x r
  rcases le_or_gt (r : ℝ) r₁ with h | h
  · rw [τlow _ h, σpos _ (h.trans h2r.le)]
  · rw [τhigh _ h.le, τpos _ h.le r.2]

end IGBlueprint.Lib.N34_4
