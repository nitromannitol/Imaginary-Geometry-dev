import IGBlueprint.Lib.PrintedP8bZeroC
import IGBlueprint.Lib.PrintedP8bZeroD
import IGBlueprint.Lib.PrintedCrossSwap
import IGBlueprint.Lib.PrintedP8bRule
import IGBlueprint.Lib.N29_12FinTwo
import IGBlueprint.Lib.N29_12FinTrans
import IGBlueprint.Lib.N29_12FinOne
import IGBlueprint.Lib.N46_1ArmSimple
import IGBlueprint.Lib.N28_4FinContact
import IGBlueprint.Lib.N22_1CutCore

/-!
After a contact with height difference in `(0, π χ]` two flow lines never cross, for `α = 0`
and `κ ≤ 2`: in the log plane, at every number of turns. The range `2 < κ < 4` is not covered
here, and neither is `α ≠ 0`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.PrintedIV.Zero

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin
  IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N28_2Fin
open IGBlueprint.PrintedIV

/-! ### Arithmetic -/

theorem r_eq {p : Seed} (hA : p.A = 0) : p.r = period p.q := by
  change p.r / fullTurn - chi p.q = 0 at hA
  have h2 : fullTurn ≠ 0 := by unfold fullTurn; positivity
  rw [sub_eq_zero, div_eq_iff h2] at hA
  rw [hA]; unfold period fullTurn; ring

theorem lam_le {k : ℝ} (hk0 : 0 < k) (hk : k ≤ 2) : lam k ≤ π * chi k := by
  have hs : 0 < √k := Real.sqrt_pos.2 hk0
  have h : √k * √k = k := Real.mul_self_sqrt hk0.le
  have e : π * (2 / √k - √k / 2) - π / √k = π * (2 - √k * √k) / (2 * √k) := by
    field_simp
    ring
  have h1 : 0 ≤ π * (2 - √k * √k) / (2 * √k) := by
    rw [h]
    exact div_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) (by positivity)
  rw [← e] at h1
  show π / √k ≤ π * (2 / √k - √k / 2)
  linarith

theorem sign_cases (e : Side) : e.sign = 1 ∨ e.sign = -1 := by
  cases e <;> simp [Side.sign]

theorem abs_of_side {e : Side} {d c : ℝ} (h : e.sign * d ∈ Ioo (-c) c) : -c < d ∧ d < c := by
  rcases sign_cases e with h' | h' <;> rw [h'] at h <;>
    exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩

/-- An odd multiple of `π χ` is not smaller than `π χ`. -/
theorem odd_false {χ d : ℝ} {e : Side} {m : ℤ} (hχ : 0 < χ) (hd : d = π * χ * (2 * m - 1))
    (h : e.sign * d ∈ Ioo (-(π * χ)) (π * χ)) : False := by
  have hp : 0 < π * χ := mul_pos Real.pi_pos hχ
  obtain ⟨h1, h2⟩ := abs_of_side h
  have h3 : (-1 : ℝ) < 2 * m - 1 := by
    by_contra hc
    have := mul_le_mul_of_nonneg_left (not_lt.1 hc) hp.le
    linarith
  have h4 : (2 * m - 1 : ℝ) < 1 := by
    by_contra hc
    have := mul_le_mul_of_nonneg_left (not_lt.1 hc) hp.le
    linarith
  have h5 : (0 : ℤ) < m := by exact_mod_cast (show (0 : ℝ) < m by linarith)
  have h6 : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by linarith)
  omega

/-- No multiple of the period lies in `(0, π χ]`. -/
theorem even_false {χ d : ℝ} {e : Side} {m : ℤ} (hχ : 0 < χ) (hd : d = π * χ * (2 * m))
    (h : e.sign * d ∈ Ioc 0 (π * χ)) : False := by
  have hp : 0 < π * χ := mul_pos Real.pi_pos hχ
  obtain ⟨n, hn⟩ : ∃ n : ℤ, e.sign * d = π * χ * (2 * n) := by
    rcases sign_cases e with h' | h'
    · exact ⟨m, by rw [h', hd, one_mul]⟩
    · exact ⟨-m, by rw [h', hd]; push_cast; ring⟩
  rw [hn] at h
  have h3 : (0 : ℝ) < 2 * n := pos_of_mul_pos_right h.1 hp.le
  have h4 : (2 * n : ℝ) ≤ 1 := le_of_mul_le_mul_left (by linarith [h.2]) hp
  have h5 : (0 : ℤ) < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
  have h6 : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
  omega

theorem apart_pi (φ : ℝ) : Apart φ (φ + π) := by
  intro n h
  have h1 : π * 1 = π * (n * 2) := by linear_combination h
  have h2 : (1 : ℝ) = n * 2 := mul_left_cancel₀ Real.pi_ne_zero h1
  have h3 : (1 : ℤ) = n * 2 := by exact_mod_cast h2
  omega

theorem apart_swap {θ φ : ℝ} (h : Apart θ φ) : Apart φ θ := fun n hn =>
  h (-n) (by push_cast; linear_combination -hn)

/-! ### Meetings of the walks -/

theorem co_of_matched {A B : Passage} {k s t : ℝ} (h : A.matchedOut B k s t) (hs : 0 < s)
    (ht : 0 < t) (ca : Continuous A.pos) (ha : ∀ q, 0 < q → LocArc A.pos q)
    (cb : Continuous B.pos) (hb : ∀ q, 0 < q → LocArc B.pos q) : Co A.pos B.pos s t := by
  obtain ⟨u1, -, v1, -, hsu, htv, hag, -⟩ := h
  obtain ⟨ς, hς0, -, hς⟩ := fol_of_arcs (α := A.pos) (β := B.pos) hsu htv ca.continuousOn
    (fun q hq => ha q (hs.trans hq.1)) cb.continuousOn (fun q hq => hb q (ht.trans hq.1)) hag
  exact ⟨u1, hsu, ς, hς0, hς⟩

/-- The rule at a meeting after which the two paths do not run together. -/
theorem rule_of {A B : Passage} {k s t : ℝ}
    (h : (A.sameIn B s t → A.matchedIn B k s t ∧ A.matchedOut B k s t) ∧
      (¬ A.sameIn B s t → A.rule B k s t))
    (hco : ¬ Co A.pos B.pos s t) (hs : 0 < s) (ht : 0 < t) (ca : Continuous A.pos)
    (ha : ∀ q, 0 < q → LocArc A.pos q) (cb : Continuous B.pos)
    (hb : ∀ q, 0 < q → LocArc B.pos q) : A.rule B k s t :=
  h.2 fun hsame => hco (co_of_matched (h.1 hsame).2 hs ht ca ha cb hb)

theorem pos_of_local {a : OffRay} {j : ℝ} {x : ℝ}
    (h : ({ a.passage with offset := j } : Passage).localArc x) : 0 < x := by
  obtain ⟨d, hd, hI, -⟩ := h
  have : x - d ∈ Ioi (0 : ℝ) := hI ⟨le_rfl, by linarith⟩
  have := mem_Ioi.1 this
  linarith

/-! ### The facts about a plane field -/

section

variable {p : Seed} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)}
  {F : WPField (sd p.q).r → PlaneRay}

/-- What is used of the plane rays from `w` and `w'`, at angles `φ` and `ψ`. -/
structure Facts (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay)
    (φ ψ : ℝ) (w w' : ℂ) (g : PlaneField) : Prop where
  gd : Gd hk hG F φ w g
  gr : Gr F φ w g
  n : Nice (ray F φ w g)
  n' : Nice (ray F (φ + π) w g)
  inj : Function.Injective (ln F φ w g)
  z : ∀ s, ln F φ w g s ≠ 0
  ne : ∀ c, ln F ψ w' g c ≠ w
  disj : ∀ a c, ln F φ w g a ≠ ln F (φ + π) w g c
  nr : Apart φ ψ → ∀ s t, ln F φ w g s = ln F ψ w' g t →
    NR p.q (hd p.q φ ψ) (ln F φ w g) (ln F ψ w' g) s t
  nr' : Apart (φ + π) ψ → ∀ s t, ln F (φ + π) w g s = ln F ψ w' g t →
    NR p.q (hd p.q (φ + π) ψ) (ln F (φ + π) w g) (ln F ψ w' g) s t

/-- The walk from the same point, at every time of the plane ray. -/
theorem walk_time (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) {u : ℂ} {φ : ℝ} {g : PlaneField}
    (hF : PlaneVersion (sd p.q) F) {a : OffRay}
    (ha : a.continuation (sd p.q) u (φ * (sd p.q).σ) (g : Fld (⊤ : Window)))
    (hh : Gh (p := sd p.q) (U := ⊤) hk hG F φ (Complex.exp u) g)
    (hg : Gd hk hG F φ (Complex.exp u) g) (hgr : Gr F φ (Complex.exp u) g)
    (h0g : ∀ s, ln F φ (Complex.exp u) g s ≠ 0) (c : ℝ) :
    ∃ s, 0 < s ∧ Complex.exp (a.u s) = ln F φ (Complex.exp u) g c ∧
      Germ (fun r => Complex.exp (a.u r)) (ln F φ (Complex.exp u) g) s c := by
  have hq : 0 < (sd p.q).q := hk.1
  have hA : (sd p.q).A = 0 := sd_A hk.1
  have hR := (hg.rd 0).ridge
  obtain ⟨x, hx, hx0, he⟩ := exists_lift (u := u) hR h0g
  have M : Match (sd p.q) (U := ⊤) (⟨{0}ᶜ, isOpen_compl_singleton⟩ : Window) g g := by
    have e : lw (sd p.q).b = fun _ => (0 : ℝ) := by
      funext w
      simp [lw, sd_b]
    unfold Match
    rw [e, Lib.N25_2.regular_zero, add_zero]
    exact fc_refl _ _
  obtain ⟨σ, hσ0, hσ⟩ := walk_fol (p := sd p.q) (hk := hk) (hG := hG) (F := F) (U := ⊤) hq hA
    ha hh hg hgr h0g (W := ⟨{0}ᶜ, isOpen_compl_singleton⟩) le_top (fun h => h rfl)
    (Complex.exp_ne_zero u) M hx hx0 he (B := Real.exp c + 1) (fun _ _ => Complex.exp_ne_zero _)
  have hc : Real.exp c ∈ Ioo (0 : ℝ) (Real.exp c + 1) := ⟨Real.exp_pos c, by linarith⟩
  have hs : 0 < σ (Real.exp c) := by
    rw [← hσ0]
    exact hσ.mono ⟨le_rfl, by positivity⟩ (Ioo_subset_Icc_self hc) hc.1
  have ef : (fun r => Complex.exp (x r)) =
      ini (Complex.exp u) (ln F φ (Complex.exp u) g) 0 := funext he
  have g1 : Germ (fun r => Complex.exp (x r)) (fun r => Complex.exp (a.u r)) (Real.exp c)
      (σ (Real.exp c)) := germ_of_fol hσ hc
  have g2 : Germ (fun r => Complex.exp (x r)) (ln F φ (Complex.exp u) g) (Real.exp c) c := by
    rw [ef]
    have := germ_ini (z := Complex.exp u) (x := ln F φ (Complex.exp u) g) (T := 0)
      (Real.exp_pos c)
    rwa [zero_add, Real.log_exp] at this
  have g3 := Germ.trans (Germ.symm g1) g2
  exact ⟨_, hs, (Germ.pos g3).symm, g3⟩

/-- The plane rays from one point in opposite directions are disjoint. -/
theorem ae_opp (hk : flowing p.q) (hk2 : p.q ≤ 2) (hG : PlaneGraph (sd p.q))
    (hF : PlaneVersion (sd p.q) F) (φ : ℝ) (u : ℂ) :
    ∀ᵐ g ∂plaw (sd p.q), ∀ a c,
      ln F φ (Complex.exp u) g a ≠ ln F (φ + π) (Complex.exp u) g c := by
  have h273 : Frozen27_3 := IGBlueprint.Lib.N29_12Fin.frozen27_3
  have h27 : IGBlueprint.Lib.N28_4Fin.Frozen27_5 := IGBlueprint.Lib.N29_12Fin.frozen27_5
  have h28 : Frozen28_2 := IGBlueprint.n28_2
  have hP : (sd p.q).good := IGBlueprint.Lib.N28_4Fin.good hk
  have hq4 : (sd p.q).q < 4 := hk.2
  have hb : (Background.plane (sd p.q).r).fits (sd p.q) := fits_plane hk
  have h1 := conic_off_rule_every_any (Background.plane (sd p.q).r) (sd p.q) u u
    (φ * (sd p.q).σ) ((φ + π) * (sd p.q).σ) hP hq4 hb trivial trivial trivial
  have h2 := (part_one h273 h27 h28 hP hq4 hb (u := u) (φ * (sd p.q).σ) trivial).2
  have h3 := (part_one h273 h27 h28 hP hq4 hb (u := u) ((φ + π) * (sd p.q).σ) trivial).2
  have h4 := ae_gh (p := sd p.q) h273 h27 h28 hP hk hb hG hF φ (Complex.exp u)
  have h5 := ae_gh (p := sd p.q) h273 h27 h28 hP hk hb hG hF (φ + π) (Complex.exp u)
  have hap := apart_pi φ
  change ∀ᵐ g ∂(Background.plane (sd p.q).r).law, _
  filter_upwards [h1, h2, h3, h4, h5,
    show ∀ᵐ g ∂(Background.plane (sd p.q).r).law, Gd hk hG F φ (Complex.exp u) g from
      ae_gd h273 h27 h28 hk hG hF φ _,
    show ∀ᵐ g ∂(Background.plane (sd p.q).r).law, Gd hk hG F (φ + π) (Complex.exp u) g from
      ae_gd h273 h27 h28 hk hG hF (φ + π) _,
    show ∀ᵐ g ∂(Background.plane (sd p.q).r).law, Gr F φ (Complex.exp u) g from
      ae_gr hk hG hF φ _,
    show ∀ᵐ g ∂(Background.plane (sd p.q).r).law, Gr F (φ + π) (Complex.exp u) g from
      ae_gr hk hG hF (φ + π) _,
    show ∀ᵐ g ∂(Background.plane (sd p.q).r).law, ∀ s, ln F φ (Complex.exp u) g s ≠ 0 from
      IGBlueprint.Lib.N46_1.ae_ray_ne hk hF φ _ 0,
    show ∀ᵐ g ∂(Background.plane (sd p.q).r).law,
        ∀ s, ln F (φ + π) (Complex.exp u) g s ≠ 0 from IGBlueprint.Lib.N46_1.ae_ray_ne hk hF (φ + π) _ 0,
    show ∀ᵐ g ∂(Background.plane (sd p.q).r).law, ∀ s t,
        ln F φ (Complex.exp u) g s = ln F (φ + π) (Complex.exp u) g t →
          NR p.q (hd p.q φ (φ + π)) (ln F φ (Complex.exp u) g)
            (ln F (φ + π) (Complex.exp u) g) s t from ae_nr h27 h28 hk hF hap _ _]
    with g hrule hF1 hF2 hh1 hh2 gd1 gd2 gr1 gr2 z1 z2 nr a c hac
  obtain ⟨s, hs, hsv, g1⟩ := walk_time (p := p) (F := F) hk hG hF hF1.1 hh1 gd1 gr1 z1 a
  obtain ⟨t, ht, htv, g2⟩ := walk_time (p := p) (F := F) hk hG hF hF2.1 hh2 gd2 gr2 z2 c
  set Fw := offGraph (Background.plane (sd p.q).r) (sd p.q) u (φ * (sd p.q).σ) g with hFw
  set Gw := offGraph (Background.plane (sd p.q).r) (sd p.q) u ((φ + π) * (sd p.q).σ) g with hGw
  have rx : Reg (p := sd p.q) (U := ⊤) hk hG F φ (Complex.exp u) g u Fw.u :=
    reg_of_cont rfl hh1 hF1.1
  have ry : Reg (p := sd p.q) (U := ⊤) hk hG F (φ + π) (Complex.exp u) g u Gw.u :=
    reg_of_cont rfl hh2 hF2.1
  have hpt : Complex.exp (Gw.u t) = Complex.exp (Fw.u s) := by rw [htv, hsv, hac]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hpt
  have hdk : deck n (Fw.u s) = Gw.u t := by
    rw [hn]; simp only [deck, fullTurn]; push_cast; ring
  obtain ⟨j, hj⟩ := hrule
  have hm := hj n s t hs ht hdk
  refine (nr a c hac).out ?_
  suffices co : Co (fun r => Complex.exp (Fw.u r)) (fun r => Complex.exp (Gw.u r)) s t from
    Co.trans (Co.trans (Germ.co (Germ.symm g1)) co) (Germ.co g2)
  by_cases hsame : ({ Fw.passage with offset := -(φ * (sd p.q).σ) -
      n * ((sd p.q).r - period (sd p.q).q) + j * period (sd p.q).q } : Passage).sameIn
        { Gw.passage with offset := -((φ + π) * (sd p.q).σ) } s t
  · exact co_of_matched (hm.1 hsame).2 hs ht rx.pos_cont
      (fun q hq => Fl.locArc (p := sd p.q) (rx.fl q hq)) ry.pos_cont
      (fun q hq => Fl.locArc (p := sd p.q) (ry.fl q hq))
  · exfalso
    have hr := hm.2 hsame
    obtain ⟨e, d, hsg⟩ := hr.1
    obtain ⟨hΔ, ⟨i, hi⟩, -⟩ := hr.2.1 e d hsg
    change e.sign * d ∈ Ioo (-π * chi p.q) (2 * lam p.q - π * chi p.q) at hΔ
    have hχ : 0 < chi p.q := chi_pos' hk
    have hle := lam_le hk.1 hk2
    have er : (sd p.q).r - period (sd p.q).q = 0 := by
      rw [r_eq (p := sd p.q) (sd_A hk.1), sub_self]
    have ed : d = π * chi p.q * (2 * ((i - n * 0 - j : ℤ) : ℝ) - 1) := by
      rw [hi]
      change -((φ + π) * chi p.q) - (-(φ * chi p.q) - n * ((sd p.q).r - period (sd p.q).q) +
        j * period p.q) + i * period p.q = _
      rw [er]; unfold period; push_cast; ring
    refine odd_false hχ ed ⟨by linarith [hΔ.1], by linarith [hΔ.2]⟩

theorem ae_facts (hk : flowing p.q) (hk2 : p.q ≤ 2) (hG : PlaneGraph (sd p.q))
    (hF : PlaneVersion (sd p.q) F) (φ ψ : ℝ) (u u' : ℂ) :
    ∀ᵐ g ∂plaw (sd p.q), Facts hk hG F φ ψ (Complex.exp u) (Complex.exp u') g := by
  have h273 : Frozen27_3 := IGBlueprint.Lib.N29_12Fin.frozen27_3
  have h27 : IGBlueprint.Lib.N28_4Fin.Frozen27_5 := IGBlueprint.Lib.N29_12Fin.frozen27_5
  have h28 : Frozen28_2 := IGBlueprint.n28_2
  have hk' : p.q ≤ 8/3 := by linarith
  have nr : ∀ α : ℝ, ∀ᵐ g ∂plaw (sd p.q), Apart α ψ → ∀ s t,
      ln F α (Complex.exp u) g s = ln F ψ (Complex.exp u') g t →
        NR p.q (hd p.q α ψ) (ln F α (Complex.exp u) g) (ln F ψ (Complex.exp u') g) s t := by
    intro α
    by_cases ha : Apart α ψ
    · exact (ae_nr h27 h28 hk hF ha _ _).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => absurd h ha
  filter_upwards [ae_gd h273 h27 h28 hk hG hF φ (Complex.exp u),
    ae_gr hk hG hF φ (Complex.exp u), ae_ray hk hF φ (Complex.exp u),
    ae_ray hk hF (φ + π) (Complex.exp u), ae_injective hk hk' hF φ (Complex.exp u),
    IGBlueprint.Lib.N46_1.ae_ray_ne hk hF φ (Complex.exp u) 0, IGBlueprint.Lib.N46_1.ae_ray_ne hk hF ψ (Complex.exp u') (Complex.exp u),
    ae_opp hk hk2 hG hF φ u, nr φ, nr (φ + π)] with g h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-! ### No crossing, on one window -/

theorem core {U : Window} (hq : 0 < p.q) (hq2 : p.q ≤ 2) (hA : p.A = 0) {h : Fld U}
    {g : PlaneField} {F₁ G₁ : OffRay} {u u' : ℂ} {v v' φ₁ φ₂ : ℝ} {j j' m : ℤ}
    (hv : φ₁ * chi p.q = v) (hv' : φ₂ * chi p.q = v')
    (hF : F₁.continuation p u v h) (hG' : G₁.continuation p u' v' h)
    (hh₁ : Gh hk hG F φ₁ (Complex.exp u) h) (hh₂ : Gh hk hG F φ₂ (Complex.exp u') h)
    (f₁ : Facts hk hG F φ₁ φ₂ (Complex.exp u) (Complex.exp u') g)
    (f₂ : Facts hk hG F φ₂ φ₁ (Complex.exp u') (Complex.exp u) g)
    (rFG : OffMeetRule p v v' F₁ G₁ j) (rGF : OffMeetRule p v' v G₁ F₁ j')
    {W : Window} (hWU : W ≤ U) (hW0 : (0 : ℂ) ∉ points W) (hw₁ : Complex.exp u ∈ points W)
    (hw₂ : Complex.exp u' ∈ points W) (M : Match p W h g)
    {s t d s' t' : ℝ} {e e' : Side}
    (hfr : (offRecv p v F₁ j m).freshAt (offInc v' G₁) s t) (hm : deck m (F₁.u s) = G₁.u t)
    (hsg : (offRecv p v F₁ j m).signed (offInc v' G₁) p.q s t e d)
    (hde : e.sign * d ∈ Ioc 0 (π * chi p.q)) (hlt : s < s' ∨ t < t')
    (hcr : (offRecv p v F₁ j m).crossesAt (offInc v' G₁) s' t' e')
    (haW : ∀ r ∈ Icc 0 (max s s'), Complex.exp (F₁.u r) ∈ points W)
    (hbW : ∀ r ∈ Icc 0 (max t t'), Complex.exp (G₁.u r) ∈ points W) : False := by
  have hχ : 0 < chi p.q := chi_pos' hk
  have hle := lam_le hk.1 hq2
  have hs : 0 < s := pos_of_local hfr.1.1
  have ht : 0 < t := pos_of_local hfr.2.1.1
  have hs' : 0 < s' := pos_of_local hcr.1.1
  have ht' : 0 < t' := pos_of_local hcr.1.2.1
  have hF' : F₁.continuation p u (φ₁ * (sd p.q).σ) h := by
    rw [show φ₁ * (sd p.q).σ = v from hv]; exact hF
  have hG'' : G₁.continuation p u' (φ₂ * (sd p.q).σ) h := by
    rw [show φ₂ * (sd p.q).σ = v' from hv']; exact hG'
  have rx : Reg hk hG F φ₁ (Complex.exp u) h u F₁.u := reg_of_cont rfl hh₁ hF'
  have ry : Reg hk hG F φ₂ (Complex.exp u') h u' G₁.u := reg_of_cont rfl hh₂ hG''
  obtain ⟨τ₁, m₁, k₁⟩ := follows (p := p) (hk := hk) (hG := hG) (F := F) (φ := φ₁) (u := u)
    (U := U) hq hA hF' hh₁ f₁.gd f₁.gr f₁.z hWU hW0 hw₁ M (X := max s s')
    (le_trans hs.le (le_max_left _ _)) haW
  obtain ⟨τ₂, m₂, k₂⟩ := follows (p := p) (hk := hk) (hG := hG) (F := F) (φ := φ₂) (u := u')
    (U := U) hq hA hG'' hh₂ f₂.gd f₂.gr f₂.z hWU hW0 hw₂ M (X := max t t')
    (le_trans ht.le (le_max_left _ _)) hbW
  have is : s ∈ Ioc 0 (max s s') := ⟨hs, le_max_left _ _⟩
  have is' : s' ∈ Ioc 0 (max s s') := ⟨hs', le_max_right _ _⟩
  have it : t ∈ Ioc 0 (max t t') := ⟨ht, le_max_left _ _⟩
  have it' : t' ∈ Ioc 0 (max t t') := ⟨ht', le_max_right _ _⟩
  set α : ℝ → ℂ := fun r => Complex.exp (F₁.u r) with hα
  set β : ℝ → ℂ := fun r => Complex.exp (G₁.u r) with hβ
  set x₁ : ℝ → ℂ := ln F φ₁ (Complex.exp u) g with hx₁
  set x₂ : ℝ → ℂ := ln F φ₂ (Complex.exp u') g with hx₂
  have g1 := k₁ s is
  have g1' := k₁ s' is'
  have g2 := k₂ t it
  have g2' := k₂ t' it'
  have contact : α s = β t := hfr.2.2
  have contact' : α s' = β t' := hcr.1.2.2
  have pt : x₁ (τ₁ s) = x₂ (τ₂ t) := by
    rw [Germ.pos g1, Germ.pos g2]; exact contact
  have pt' : x₁ (τ₁ s') = x₂ (τ₂ t') := by
    rw [Germ.pos g1', Germ.pos g2']; exact contact'
  -- the difference of the heights
  obtain ⟨i, hi⟩ : ∃ i : ℤ, d = (v - v') + i * period p.q := by
    obtain ⟨-, f, -, -, a, b, -, hgap⟩ := hsg
    refine ⟨(b - a) - j + m * 0, ?_⟩
    rw [hgap]
    change -v' - (-v - m * (p.r - period p.q) + j * period p.q) + _ = _
    rw [r_eq hA]; push_cast; ring
  have hD : v - v' = hd p.q φ₁ φ₂ := by rw [← hv, ← hv']; unfold hd; ring
  rw [hD] at hi
  by_cases hap : Apart φ₁ φ₂
  swap
  · unfold Apart at hap
    push Not at hap
    obtain ⟨N, hN⟩ := hap
    refine even_false (m := i - N) hχ ?_ hde
    rw [hi]
    unfold hd period
    push_cast
    linear_combination (-(chi p.q)) * hN
  have nco : ¬ Co α β s t := fun co =>
    (f₁.nr hap _ _ pt).out (Co.trans (Co.trans (Germ.co (Germ.symm g1)) co) (Germ.co g2))
  have cα : Continuous α := rx.pos_cont
  have cβ : Continuous β := ry.pos_cont
  have lα : ∀ q, 0 < q → LocArc α q := fun q hq' => (rx.fl q hq').locArc
  have lβ : ∀ q, 0 < q → LocArc β q := fun q hq' => (ry.fl q hq').locArc
  have hrule : (offRecv p v F₁ j m).rule (offInc v' G₁) p.q s t :=
    rule_of (rFG m s t hs ht hm) nco hs ht cα lα cβ lβ
  obtain ⟨hΔ, -, -, -, hpos⟩ := hrule.2.1 e d hsg
  obtain ⟨⟨-, f, hf, hon⟩, -⟩ := hpos.1 hde.1
  have hΔlt : e.sign * d < π * chi p.q := by linarith [hΔ.2]
  have hD' : e.sign * (hd p.q φ₁ φ₂ + i * period p.q) ∈ Ioo 0 (π * chi p.q) := by
    rw [← hi]; exact ⟨hde.1, hΔlt⟩
  have hap' : Apart (φ₁ + π) φ₂ := by
    intro N hN
    refine odd_false (m := i - N) hχ ?_ (e := e) (d := d)
      ⟨by linarith [hde.1, mul_pos Real.pi_pos hχ], hΔlt⟩
    rw [hi]
    unfold hd period
    push_cast
    linear_combination (-(chi p.q)) * hN
  -- the contact, on the plane rays
  have hf₁ : f.straight (pass x₁) (τ₁ s) := Germ.straight (Germ.symm g1) (f := f) hf
  have hon₁ : ∀ᶠ r in 𝓝 (τ₂ t), 0 ≤ f.height e (pass x₂) r :=
    Germ.nhds (Germ.symm g2) (p := fun w => 0 ≤ -e.sign * (f.F w).im) hon
  have eπ : hd p.q (φ₁ + π) φ₂ = hd p.q φ₁ φ₂ + π * chi p.q := by unfold hd; ring
  have stays := plane_stays (k := p.q) (D := hd p.q φ₁ φ₂) hχ
    (e₁ := ray F φ₁ (Complex.exp u) g) (e₁' := ray F (φ₁ + π) (Complex.exp u) g)
    (e₂ := ray F φ₂ (Complex.exp u') g) (w₁ := Complex.exp u) (w₂ := Complex.exp u')
    f₁.n f₁.n' f₁.inj f₁.disj f₁.ne (f₂.n.ridge _) (f₁.nr hap)
    (fun a c hac => eπ ▸ f₁.nr' hap' a c hac) (e := e) (n := i) hD' (a := τ₁ s) (c := τ₂ t)
    pt (f := f) hf₁ hon₁
  obtain ⟨hpaired, f', hf', hsw'⟩ := hcr
  by_cases htt : t < t'
  · have h1 : f'.straight (pass x₁) (τ₁ s') := Germ.straight (Germ.symm g1') (f := f') hf'
    have h2 : f'.switched e' (pass x₂) (τ₂ t') := switched_germ (f := f') g2' hsw'
    exact stays.1 (τ₁ s') (τ₂ t') (m₂ it it' htt) pt' e' f' h1 h2
  have hss : s < s' := hlt.resolve_right htt
  have hτs : τ₁ s < τ₁ s' := m₁ is is' hss
  rcases (not_lt.1 htt).lt_or_eq with htt' | htt'
  swap
  · have : x₁ (τ₁ s') = x₁ (τ₁ s) := by rw [pt', pt, htt']
    exact hτs.ne' (f₁.inj this)
  -- the same contact, read from the second line
  have hm' : deck (-m) (G₁.u t) = F₁.u s := by
    rw [← hm]; simp only [deck]; push_cast; ring
  have nco' : ¬ Co β α t s := fun co => nco (Co.symm co)
  have hrule' : (offRecv p v' G₁ j' (-m)).rule (offInc v F₁) p.q t s :=
    rule_of (rGF (-m) t s ht hs hm') nco' ht hs cβ lβ cα lα
  obtain ⟨e₂, d₂, hsg₂⟩ := hrule'.1
  obtain ⟨hΔ₂, -, hneg₂, -, hpos₂⟩ := hrule'.2.1 e₂ d₂ hsg₂
  obtain ⟨i₂, hi₂⟩ : ∃ i₂ : ℤ, d₂ = -(hd p.q φ₁ φ₂) + i₂ * period p.q := by
    obtain ⟨-, f₀, -, -, a, b, -, hgap⟩ := hsg₂
    refine ⟨(b - a) - j' - m * 0, ?_⟩
    rw [hgap, ← hD]
    change -v - (-v' - ((-m : ℤ) : ℝ) * (p.r - period p.q) + j' * period p.q) + _ = _
    rw [r_eq hA]; push_cast; ring
  have hΔ₂lt : e₂.sign * d₂ < π * chi p.q := by linarith [hΔ₂.2]
  have hP : (0 : ℝ) < π * chi p.q := mul_pos Real.pi_pos hχ
  have b₁ := abs_of_side (e := e) (d := d) (c := π * chi p.q) ⟨by linarith [hde.1], hΔlt⟩
  have b₂ := abs_of_side (e := e₂) (d := d₂) (c := π * chi p.q) ⟨by linarith [hΔ₂.1], hΔ₂lt⟩
  have hsum : d + d₂ = 2 * π * chi p.q * ((i + i₂ : ℤ) : ℝ) := by
    rw [hi, hi₂]; unfold period; push_cast; ring
  have hi0 : i + i₂ = 0 := by
    have h1 : (-1 : ℝ) < ((i + i₂ : ℤ) : ℝ) := by
      by_contra hc
      have := mul_le_mul_of_nonneg_left (not_lt.1 hc) (show 0 ≤ 2 * π * chi p.q by linarith)
      linarith [b₁.1, b₂.1]
    have h2 : ((i + i₂ : ℤ) : ℝ) < 1 := by
      by_contra hc
      have := mul_le_mul_of_nonneg_left (not_lt.1 hc) (show 0 ≤ 2 * π * chi p.q by linarith)
      linarith [b₁.2, b₂.2]
    have h3 : (-1 : ℤ) < i + i₂ := by exact_mod_cast h1
    have h4 : i + i₂ < 1 := by exact_mod_cast h2
    omega
  have hdd : d₂ = -d := by
    rw [hi0] at hsum; simp at hsum; linarith
  have hne : e₂.sign * d₂ ≠ 0 := by
    have hd0 : d ≠ 0 := fun h0 => by
      have := hde.1; rw [h0, mul_zero] at this; exact lt_irrefl _ this
    rw [hdd]
    rcases sign_cases e₂ with h1 | h1 <;> rw [h1] <;> simpa using hd0
  rcases lt_or_gt_of_ne hne with hneg | hgt
  · have c1 := hneg₂.1 hneg
    have c2 : (s, t) ∈ (offInc v F₁).crossPairs (offRecv p v' G₁ j' (-m)) :=
      mem_crossPairs_swap (show (t, s) ∈ (offRecv p v' G₁ j' (-m)).crossPairs (offInc v F₁) from
        ⟨e₂, c1⟩)
    obtain ⟨e₃, -, f₃, hf₃, hsw₃⟩ := c2
    have h1 : f₃.straight (pass x₁) (τ₁ s) := Germ.straight (Germ.symm g1) (f := f₃) hf₃
    have h2 : f₃.switched e₃ (pass x₂) (τ₂ t) := switched_germ (f := f₃) g2 hsw₃
    exact stays.2 e₃ f₃ h1 h2
  · obtain ⟨⟨-, f₀, hf₀, hon₀⟩, -⟩ := hpos₂.1 hgt
    have h1 : f₀.straight (pass x₂) (τ₂ t) := Germ.straight (Germ.symm g2) (f := f₀) hf₀
    have h2 : ∀ᶠ r in 𝓝 (τ₁ s), 0 ≤ f₀.height e₂ (pass x₁) r :=
      Germ.nhds (Germ.symm g1) (p := fun w => 0 ≤ -e₂.sign * (f₀.F w).im) hon₀
    have eD : hd p.q φ₂ φ₁ = -(hd p.q φ₁ φ₂) := by unfold hd; ring
    have eπ' : hd p.q (φ₂ + π) φ₁ = hd p.q φ₂ φ₁ + π * chi p.q := by unfold hd; ring
    have hD₂ : e₂.sign * (hd p.q φ₂ φ₁ + i₂ * period p.q) ∈ Ioo 0 (π * chi p.q) := by
      rw [eD, ← hi₂]; exact ⟨hgt, hΔ₂lt⟩
    have hap₂ : Apart (φ₂ + π) φ₁ := by
      intro N hN
      refine odd_false (m := i₂ - N) hχ ?_ (e := e₂) (d := d₂)
        ⟨by linarith, hΔ₂lt⟩
      rw [hi₂]
      unfold hd period
      push_cast
      linear_combination (-(chi p.q)) * hN
    have stays' := plane_stays (k := p.q) (D := hd p.q φ₂ φ₁) hχ
      (e₁ := ray F φ₂ (Complex.exp u') g) (e₁' := ray F (φ₂ + π) (Complex.exp u') g)
      (e₂ := ray F φ₁ (Complex.exp u) g) (w₁ := Complex.exp u') (w₂ := Complex.exp u)
      f₂.n f₂.n' f₂.inj f₂.disj f₂.ne (f₁.n.ridge _) (f₂.nr (apart_swap hap))
      (fun a c hac => eπ' ▸ f₂.nr' hap₂ a c hac) (e := e₂) (n := i₂) hD₂ (a := τ₂ t)
      (c := τ₁ s) pt.symm (f := f₀) h1 h2
    have c2 : (t', s') ∈ (offInc v' G₁).crossPairs (offRecv p v F₁ j m) :=
      mem_crossPairs_swap (show (s', t') ∈ (offRecv p v F₁ j m).crossPairs (offInc v' G₁) from
        ⟨e', hpaired, f', hf', hsw'⟩)
    obtain ⟨e₃, -, f₃, hf₃, hsw₃⟩ := c2
    have h3 : f₃.straight (pass x₂) (τ₂ t') := Germ.straight (Germ.symm g2') (f := f₃) hf₃
    have h4 : f₃.switched e₃ (pass x₁) (τ₁ s') := switched_germ (f := f₃) g1' hsw₃
    exact stays'.1 (τ₂ t') (τ₁ s') hτs pt'.symm e₃ f₃ h3 h4

end

/-! ### The theorem -/

/-- **Contact stays, `α = 0`, `κ ≤ 2`.** -/
theorem offContactStays_of_A_zero (b : Background) (p : Seed) (u u' : ℂ) (v v' : ℝ)
    (hp : p.good) (hk : p.q ≤ 2) (hb : b.fits p) (h₀ : 0 ∈ points b.U)
    (hu : Complex.exp u ∈ points b.U) (hu' : Complex.exp u' ∈ points b.U)
    (hne : Complex.exp u ≠ Complex.exp u') (hA : p.A = 0) :
    ∀ᵐ h ∂b.law, ∀ j : ℤ,
      OffMeetRule p v v' (offGraph b p u v h) (offGraph b p u' v' h) j →
      ∀ m : ℤ,
        let F := offGraph b p u v h
        let G := offGraph b p u' v' h
        let A := offRecv p v F j m
        let B := offInc v' G
        ∀ s t e d, A.freshAt B s t → deck m (F.u s) = G.u t → A.signed B p.q s t e d →
          e.sign * d ∈ Ioc 0 (π * chi p.q) →
            ∀ s' t' e', s < s' ∨ t < t' → ¬ A.crossesAt B s' t' e' := by
  have h273 : Frozen27_3 := IGBlueprint.Lib.N29_12Fin.frozen27_3
  have h27 : IGBlueprint.Lib.N28_4Fin.Frozen27_5 := IGBlueprint.Lib.N29_12Fin.frozen27_5
  have h28 : Frozen28_2 := IGBlueprint.n28_2
  have hq4 : p.q < 4 := by linarith
  have hf : flowing p.q := flowing_of hp hq4
  have hq : 0 < p.q := hf.1
  have hχ : 0 < chi p.q := chi_pos' hf
  obtain ⟨hG, ⟨F, hF⟩, -⟩ := graph28_3 h27 h28 hf
  set φ₁ := v / chi p.q with hφ₁
  set φ₂ := v' / chi p.q with hφ₂
  have hv : φ₁ * chi p.q = v := div_mul_cancel₀ v hχ.ne'
  have hv' : φ₂ * chi p.q = v' := div_mul_cancel₀ v' hχ.ne'
  have hP : (sd p.q).good := IGBlueprint.Lib.N28_4Fin.good hf
  set W0 : Window := ⟨{0}ᶜ, isOpen_compl_singleton⟩ with hW0def
  have harm : Harmonic (points W0) (lw p.b) := fun w hw => by
    have h1 := (analyticAt_id (𝕜 := ℂ) (z := w)).harmonicAt_log_norm hw
    exact h1.const_smul (c := -p.b)
  have hψ : ∀ c, ∃ ψ : PlaneTest, insideCompactly (cw c) W0 →
      ∀ z ∈ points (cw c), ψ z = lw p.b z := fun c => by
    by_cases hc : insideCompactly (cw c) W0
    · obtain ⟨f, hf1, hf2⟩ := Lib.N25_2.exists_cutoff hc.1 hc.2 harm
      exact ⟨⟨f, hf1.1, hf1.2.1, by simp⟩, fun _ => hf2⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose ψ hψ using hψ
  have hQ : ∀ᵐ H ∂plaw (sd p.q), ∀ c : Finset (ℕ × ℕ),
      Facts hf hG F φ₁ φ₂ (Complex.exp u) (Complex.exp u')
          (reduceField (sd p.q).r (H + regular ⊤ (ψ c))).rep ∧
        Facts hf hG F φ₂ φ₁ (Complex.exp u') (Complex.exp u)
          (reduceField (sd p.q).r (H + regular ⊤ (ψ c))).rep :=
    ae_all_iff.2 fun c =>
      (ae_slide hP (ψ c) (ae_facts hf hk hG hF φ₁ φ₂ u u')).and
        (ae_slide hP (ψ c) (ae_facts hf hk hG hF φ₂ φ₁ u' u))
  have elaw : plaw p = plaw (sd p.q) := by
    show (Background.plane p.r).law = (Background.plane (sd p.q).r).law
    rw [sd_r hq hA]
  rw [← elaw] at hQ
  filter_upwards [ae_carry_fld hp hb hQ,
    ae_gh h273 h27 h28 hp hf hb hG hF φ₁ (Complex.exp u),
    ae_gh h273 h27 h28 hp hf hb hG hF φ₂ (Complex.exp u'),
    (part_one h273 h27 h28 hp hq4 hb (u := u) v hu).2,
    (part_one h273 h27 h28 hp hq4 hb (u := u') v' hu').2,
    offMeetRuleAe b p u' u v' v hp hq4 hb h₀ hu' hu hne.symm] with h hcar hh₁ hh₂ cF cG hsw
  obtain ⟨j', rGF⟩ := hsw
  intro j rFG m F₁ G₁ A B s t e d hfr hm hsg hde s' t' e' hlt hcr
  have rx : Reg hf hG F φ₁ (Complex.exp u) h u F₁.u :=
    reg_of_cont hv hh₁ cF.1
  have ry : Reg hf hG F φ₂ (Complex.exp u') h u' G₁.u :=
    reg_of_cont hv' hh₂ cG.1
  have hs : 0 < s := pos_of_local hfr.1.1
  have ht : 0 < t := pos_of_local hfr.2.1.1
  -- a window round the two arcs
  set K : Set ℂ := (fun r => Complex.exp (F₁.u r)) '' Icc 0 (max s s') ∪
    (fun r => Complex.exp (G₁.u r)) '' Icc 0 (max t t') with hKdef
  have hK : IsCompact K :=
    (isCompact_Icc.image rx.pos_cont).union (isCompact_Icc.image ry.pos_cont)
  have i0 : (0 : ℝ) ∈ Icc 0 (max s s') := ⟨le_rfl, le_trans hs.le (le_max_left _ _)⟩
  have j0 : (0 : ℝ) ∈ Icc 0 (max t t') := ⟨le_rfl, le_trans ht.le (le_max_left _ _)⟩
  have hcon : IsConnected K := by
    refine IsConnected.union ⟨Complex.exp (F₁.u s), ⟨s, ⟨hs.le, le_max_left _ _⟩, rfl⟩,
      ⟨t, ⟨ht.le, le_max_left _ _⟩, (show Complex.exp (F₁.u s) = Complex.exp (G₁.u t) from
        hfr.2.2).symm⟩⟩ ?_ ?_
    · exact (isConnected_Icc (le_trans hs.le (le_max_left _ _))).image _
        rx.pos_cont.continuousOn
    · exact (isConnected_Icc (le_trans ht.le (le_max_left _ _))).image _
        ry.pos_cont.continuousOn
  set U' : Window := ⟨points b.U \ {0}, b.U.isOpen.sdiff isClosed_singleton⟩ with hU'
  have hKU : K ⊆ points U' := by
    rintro z (⟨r, -, rfl⟩ | ⟨r, -, rfl⟩)
    · exact ⟨rx.mem r, Complex.exp_ne_zero _⟩
    · exact ⟨ry.mem r, Complex.exp_ne_zero _⟩
  obtain ⟨c, hKc, -, hin⟩ := window_of (U := U') U'.isOpen hK hcon hKU
  have hcl : closure (points (cw c)) ⊆ points U' := hin.2
  have hWU : cw c ≤ b.U := fun z hz => (hcl (subset_closure hz)).1
  have hW0 : (0 : ℂ) ∉ points (cw c) := fun h0 => (hcl (subset_closure h0)).2 rfl
  have hin0 : insideCompactly (cw c) W0 := ⟨hin.1, fun z hz => (hcl hz).2⟩
  have hinb : insideCompactly (cw c) b.U := ⟨hin.1, fun z hz => (hcl hz).1⟩
  have hw₁ : Complex.exp u ∈ points (cw c) := by
    have e0 : Complex.exp (F₁.u 0) = Complex.exp u := by rw [rx.zero 0 le_rfl]
    exact e0 ▸ hKc (Or.inl ⟨0, i0, rfl⟩)
  have hw₂ : Complex.exp u' ∈ points (cw c) := by
    have e0 : Complex.exp (G₁.u 0) = Complex.exp u' := by rw [ry.zero 0 le_rfl]
    exact e0 ▸ hKc (Or.inr ⟨0, j0, rfl⟩)
  obtain ⟨H, hH, hcarry⟩ := hcar c ⟨_, hw₁⟩ hinb
  obtain ⟨f₁, f₂⟩ := hH c
  set g := (reduceField (sd p.q).r (H + regular ⊤ (ψ c))).rep with hg
  have M : Match p (cw c) h g := by
    have hr := Lib.N21_2.seed_r_pos hP
    have c1 : fieldCongr (sd p.q).r g (H + regular ⊤ (ψ c)) :=
      Lib.N25_2Pin.reduce_eq_iff.1 (Lib.N25_2Pin.rep_spec Lib.N46_2Fin.top_ne hr _).1
    rw [sd_r hq hA] at c1
    have c2 := fc_restrict (le_top : cw c ≤ ⊤) c1
    have hli : LocallyIntegrableOn (ψ c) (points (⊤ : Window)) :=
      (ψ c).contDiff.continuous.locallyIntegrable.locallyIntegrableOn _
    have e1 : regular (cw c) (ψ c) = regular (cw c) (lw p.b) :=
      regular_congr fun z hz => hψ c hin0 z hz
    rw [restrict_add le_top, Lib.N4_1.restrictField_regular le_top hli, e1] at c2
    have c3 : fieldCongr p.r (restrictField (cw c) h + regular (cw c) (lw p.b))
        (restrictField (cw c) H + regular (cw c) (lw p.b)) := by
      obtain ⟨n, hn⟩ := hcarry
      exact ⟨n, (congrArg (· + regular (cw c) (lw p.b)) hn).trans
        (Lib.N22_1Fin.shift_add _ _ _).symm⟩
    exact fc_trans c3 (fc_symm c2)
  exact core (hk := hf) (hG := hG) (F := F) hq hk hA hv hv' cF.1 cG.1 hh₁ hh₂ f₁ f₂ rFG rGF hWU
    hW0 hw₁ hw₂ M hfr hm hsg hde hlt hcr (fun r hr => hKc (Or.inl ⟨r, hr, rfl⟩))
    (fun r hr => hKc (Or.inr ⟨r, hr, rfl⟩))


end IGBlueprint.PrintedIV.Zero
