import IGBlueprint.Lib.N72_4FinMrgTop

/-!
# Node 72.4, the merging: the two cases of a contact

`case_later`: the wall is a chord before and after the contact. `case_first`: it is a chord until the contact, and another chord from the contact on.
In both cases every line of the flat field from a point `z` right of `x`, near `x` and off the wall joins the wall.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_6Fin (Lk run_c)

variable {A : Curve} {x t ε r k h : ℝ} {U U' : TestFamily}

/-- The curve runs along the lines of the field `f` in the disc, outside of a null set of starts. -/
def Goes (k h : ℝ) (U : TestFamily) {x r : ℝ} (f : Fld (hb x r)) (ε : ℝ) (N : Set ℝ) (C : Curve) : Prop :=
  ∀ y ∉ N, ∀ (V : Window) (J : Set ℝ) (E : Curve) (s₁ : ℝ), points V ⊆ points (hb x r) → points V ⊆ Metric.ball (x:ℂ) ε → s₁ ∈ Icc (0:ℝ) 1 → E.Simple →
    Ln k h U J (restrictField V f) y E s₁ → Along C E s₁

/-- The conclusion for one contact. -/
def Catches (k h : ℝ) (U : TestFamily) {x r : ℝ} (f : Fld (hb x r)) (A : Curve) (t ε : ℝ) : Prop :=
  ∃ δ > 0, ∀ z ∈ Ioo x (x+δ), realPt z ∉ A.trace → ∀ (C : Curve) (N : Set ℝ), FlatL z C → volume N = 0 → Goes k h U f ε N C → Joins C A x ε t

/-- The points of the wall in a view. -/
theorem view_ball {m : ℝ} {V : Window} {J : Set ℝ} {f : Fld V} {ta tb : ℝ} {c : Curve} {F : HField} {Θ : ℂ → ℂ} {θ : ℂ → ℝ} {τ : ℝ → ℝ}
    (hv : View k h m U' J f A ta tb c F Θ θ τ) (hV : points V ⊆ Metric.ball (x:ℂ) ε) (hJ : J ⊆ Ioo (x-ε) (x+ε)) : ∀ q ∈ Ioc ta tb, A.run q ∈ bl x ε := by
  intro q hq
  obtain ⟨-, w, hw, e, -⟩ := hv.track q hq
  rw [e]
  rcases hw with hw | ⟨y, hy, rfl⟩
  · exact ⟨w, hV hw, rfl⟩
  · refine ⟨_, Metric.mem_ball.2 ?_, rfl⟩
    have := hJ hy
    show dist (y:ℂ) x < ε
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- A real point of the chord is a real point of the wall. -/
theorem view_real {m : ℝ} {V : Window} {J : Set ℝ} {f : Fld V} {ta tb : ℝ} {c : Curve} {F : HField} {Θ : ℂ → ℂ} {θ : ℂ → ℝ} {τ : ℝ → ℝ}
    (hv : View k h m U' J f A ta tb c F Θ θ τ) {q y' : ℝ} (hq : q ∈ Ioc ta tb) (e : c.run (τ q) = realPt y') : ∃ y ∈ J, A.run q = realPt y := by
  obtain ⟨-, w, hw, e1, e2⟩ := hv.track q hq
  rcases hw with hw | ⟨y, hy, rfl⟩
  · have h1 : 0 < (Θ w).im := hv.crd.maps hw
    have h2 : Θ w = (y' : ℂ) := OnePoint.coe_injective (e2.symm.trans e)
    rw [h2, Complex.ofReal_im] at h1
    exact absurd h1 (lt_irrefl _)
  · exact ⟨y, hy, e1⟩

/-- **After a common point the probe runs along the wall**, if a line of the field which joins the wall before this point is known. -/
theorem goes_on {V : Window} {J : Set ℝ} {f : Fld V} {C : Curve} {tb a b y ε₀ : ℝ} (hA : A.Simple) (hC : C.Simple) (ha : 0 ≤ a) (htb : tb ≤ 1)
    (J₀ : Jl k h U J f A x ε₀ tb a b y) (hal : ∀ (E : Curve) (s₁ : ℝ), s₁ ∈ Icc (0:ℝ) 1 → E.Simple → Ln k h U J f y E s₁ → Along C E s₁)
    {ρ q : ℝ} (hρ : ρ ∈ Ico (0:ℝ) 1) (hq : q ∈ Icc b tb) (e : C.run ρ = A.run q) : ∃ r' ∈ Ico ρ 1, Lk C.run A.run ρ q r' tb := by
  obtain ⟨E, s, v, s₁, hL, hE, h0, h1, h2, hv, -, -, -, hl, -⟩ := J₀
  obtain ⟨s', hs', h3, h4⟩ := lk_cut hA hE hl h0 h2 (ha.trans hv.1.le) htb ⟨hv.2.le.trans hq.1, hq.2⟩
  obtain ⟨r', hr', h5⟩ := hal E s₁ ⟨h0.trans h1, h2⟩ hE hL ρ hρ s' ⟨h0.trans hs'.1, hs'.2⟩ (e.trans h3.top.symm)
  exact ⟨r', hr', lk_glue h5 h4⟩

/-- The discs at a contact. -/
theorem discs (hA : A.Simple) (ht : t ∈ Ioo (0:ℝ) 1) (hx : A.run t = realPt x) (hε : 0 < ε) {ta tb : ℝ} (hta : ta < t) (htb : t < tb) :
    ∃ ε' > 0, ε' ≤ ε ∧ A.run 0 ∉ bl x ε' ∧ Disjoint (bl x ε') (A.run '' Icc tb 1) ∧ (∀ q ∈ Icc 0 t, A.run q ∈ bl x ε' → ta < q) ∧
      ∃ ε₀ > 0, ε₀ ≤ ε' ∧ ∀ q ∈ Icc 0 t, A.run q ∈ bl x ε₀ → A.run '' Icc q t ⊆ bl x ε' := by
  have iA : InjOn A.run (Icc 0 1) := hA
  have htI : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  obtain ⟨e₁, h1, h2⟩ := off_ball (x := x) (isClosed_singleton (x := A.run 0)) fun h => ht.1.ne' (iA htI ⟨le_rfl, zero_le_one⟩ (hx.trans h))
  obtain ⟨e₂, h3, h4⟩ := off_ball (x := x) ((isCompact_Icc (a := tb) (b := 1)).image (run_c A)).isClosed (by
    rintro ⟨q, hq, e⟩
    have := iA ⟨(ht.1.trans htb).le.trans hq.1, hq.2⟩ htI (e.trans hx.symm)
    linarith [hq.1])
  obtain ⟨ε', h5, h6, h7⟩ := near_back hA ht hx (lt_min hε (lt_min h1 h3)) hta
  obtain ⟨ε₀, h8, h9, h10⟩ := near_back hA ht hx h5 hta
  exact ⟨ε', h5, h6.trans (min_le_left _ _), fun h => disjoint_left.1 h2 (bl_mono (h6.trans ((min_le_right _ _).trans (min_le_left _ _))) h) rfl,
    h4.mono_left (bl_mono (h6.trans ((min_le_right _ _).trans (min_le_right _ _)))), fun q hq h => (h7 q hq h).1, ε₀, h8, h9, fun q hq h => (h10 q hq h).2⟩

/-- **A contact inside of a view.** -/
theorem case_later (hcar : CarryStep) (hA : A.Simple) (hAh : A.trace ⊆ closure half) (ht : t ∈ Ioo (0:ℝ) 1) (hx : A.run t = realPt x) {f : Fld (hb x r)}
    (hε : 0 < ε) {m ta tb : ℝ} (hok : ∀ c F, (Word.one .left (-m) h, c, F) ∈ U' → ChdOk k h m U c F) (htt : t ∈ Ioo ta tb)
    (hv : HasView k h m U' f A ta tb ε fun J _ => x ∈ J) : Catches k h U f A t ε := by
  obtain ⟨V, J, c, F, Θ, θ, τ, hVf, hV, hJ, hxJ, hv⟩ := hv
  obtain ⟨ε', h1, h2, h3, h4, -, ε₀, h5, h6, h7⟩ := discs hA ht hx hε htt.1 htt.2
  obtain ⟨⟨δ, hδ, h8⟩, -⟩ := hcar _ _ _ U U' V J _ A ta tb c F Θ θ τ (hok c F hv.mem) hv hA hAh t ⟨htt.1, htt.2.le⟩ x hxJ hx ε₀ h5
  refine ⟨δ, hδ, fun z hz hzA C N hC hN hg => ?_⟩
  obtain ⟨a, b, ha, -, hbt, harc, ⟨y', hy', hyN', J'⟩, y, hy, hyN, J₀⟩ := h8 z hz hzA N hN
  have hal : ∀ y ∉ N, ∀ (E : Curve) (s₁ : ℝ), s₁ ∈ Icc (0:ℝ) 1 → E.Simple → Ln k h U J (restrictField V f) y E s₁ → Along C E s₁ :=
    fun y hy E s₁ => hg y hy V J E s₁ hVf hV
  obtain ⟨σ, v₀, σ₁, g1, g2, g3, g4, g5, g6, g7⟩ := caught_of hA hAh ht hx htt.2.le hv.hi hC h1 h6 h3 h7 hzA ha hbt harc hal hy'.2 hyN' J' hy hyN J₀
  obtain ⟨r', hr', hl⟩ := goes_on hA hC.simple ha hv.hi.le J₀ (hal y hyN) (ρ := σ₁) (q := t) ⟨(g1.trans g2).le, g3⟩ ⟨hbt, htt.2.le⟩ g6.top
  refine joins_of hA ht htt.2 hv.hi hC.simple h2 ha hbt harc h4 ?_ g1 g2 g4 g5 g6 g7 hr'.2 hl
  rintro _ ⟨q, hq, rfl⟩
  exact view_ball hv hV hJ q ⟨htt.1.trans_le hq.1, hq.2⟩

/-- **The first contact.** -/
theorem case_first (hcar : CarryStep) (htail : TailStep) (hA : A.Simple) (hAh : A.trace ⊆ closure half) (ht : t ∈ Ioo (0:ℝ) 1) (hx : A.run t = realPt x)
    {f : Fld (hb x r)} (hε : 0 < ε) {m ta tb : ℝ} (hok : ∀ m, m = 0 ∨ m = 1 → ∀ c F, (Word.one .left (-m) h, c, F) ∈ U' → ChdOk k h m U c F)
    (harc' : ∀ q ∈ Ioo ta t, A.run q ∈ half) (hva : HasView k h m U' f A ta t ε fun J _ => x ∈ J)
    (hvb : HasView k h 0 U' f A t tb ε fun J τ => (∃ r' > 0, J = Ioo (x-r') x) ∧ Tendsto τ (𝓝[>] t) (𝓝 0)) : Catches k h U f A t ε := by
  obtain ⟨V, J, c, F, Θ, θ, τ, hVf, hV, hJ, hxJ, hv⟩ := hva
  obtain ⟨V₂, J₂, c₂, F₂, Θ₂, θ₂, τ₂, hVf₂, hV₂, hJ₂, ⟨⟨r₂, hr₂, eJ⟩, hτ₂⟩, hv₂⟩ := hvb
  have hok₂ := hok 0 (.inl rfl) c₂ F₂ hv₂.mem
  -- the contacts of the wall after `t`
  have acc : ∀ η > 0, ∃ q ∈ Ioo t (t+η), q ≤ tb ∧ ∃ y ∈ J₂, A.run q = realPt y := by
    intro η hη
    set q₁ := min (t + η/2) tb with hq₁
    have h1 : q₁ ∈ Ioc t tb := ⟨lt_min (by linarith) hv₂.lt, min_le_right _ _⟩
    have h2 := (hv₂.track q₁ h1).1
    obtain ⟨ρ, hρ, y, -, e⟩ := hok₂.acc rfl _ h2.1
    obtain ⟨q₂, h3, h4⟩ := ((hτ₂.eventually (gt_mem_nhds hρ.1)).and (Ioo_mem_nhdsGT h1.1)).exists
    have h5 : Icc q₂ q₁ ⊆ Ioc t tb := fun q hq => ⟨h4.1.trans_le hq.1, hq.2.trans h1.2⟩
    obtain ⟨q, hq, e2⟩ := intermediate_value_Icc h4.2.le (hv₂.cont.mono h5) ⟨le_of_lt h3, hρ.2.le⟩
    obtain ⟨y', hy', e3⟩ := view_real hv₂ (h5 hq) (e2.symm ▸ e)
    exact ⟨q, ⟨(h5 hq).1, by linarith [hq.2, min_le_left (t + η/2) tb]⟩, (h5 hq).2, y', hy', e3⟩
  obtain ⟨ε', h1, h2, h3, h4, hta, ε₀, h5, h6, h7⟩ := discs hA ht hx hε hv.lt hv₂.lt
  obtain ⟨⟨δ, hδ, h8⟩, -⟩ := hcar _ _ _ U U' V J _ A ta t c F Θ θ τ (hok m hv.mark c F hv.mem) hv hA hAh t ⟨hv.lt, le_rfl⟩ x hxJ hx ε₀ h5
  refine ⟨δ, hδ, fun z hz hzA C N hC hN hg => ?_⟩
  obtain ⟨a, b, ha, -, hbt, harc, ⟨y', hy', hyN', J'⟩, y, hy, hyN, J₀⟩ := h8 z hz hzA N hN
  obtain ⟨σ, v₀, σ₁, g1, g2, g3, g4, g5, g6, g7⟩ := caught_of hA hAh ht hx le_rfl ht.2 hC h1 h6 h3 h7 hzA ha hbt harc
    (fun y hy E s₁ => hg y hy V J E s₁ hVf hV) hy'.2 hyN' J' hy hyN J₀
  have hσ₁ : σ₁ ∈ Ioo (0:ℝ) 1 := ⟨g1.trans g2, g3⟩
  have iC : InjOn C.run (Icc 0 1) := hC.simple
  have hland : ∀ q ∈ Ioo σ σ₁, C.run q ∈ half := by
    intro q hq
    obtain ⟨q', hq', e⟩ := (g6.image ▸ mem_image_of_mem C.run ⟨hq.1.le, hq.2.le⟩ : C.run q ∈ A.run '' Icc v₀ t)
    have h9 : ta < v₀ := hta v₀ ⟨ha.trans g4.1.le, g4.2.le.trans hbt⟩ (by rw [← g6.bot]; exact g7 ⟨σ, ⟨g1.le, g2.le⟩, rfl⟩)
    rw [← e]
    refine harc' q' ⟨h9.trans_le hq'.1, lt_of_le_of_ne hq'.2 fun h => ?_⟩
    rw [h] at e
    have := iC ⟨(g1.trans hq.1).le, (hq.2.trans g3).le⟩ ⟨hσ₁.1.le, hσ₁.2.le⟩ (e.symm.trans g6.top.symm)
    linarith [hq.2]
  obtain ⟨r', hr', hl⟩ := htail A C x t tb σ₁ hA hAh hC.simple hC.upper ⟨ht.1, hv₂.lt⟩ hv₂.hi hσ₁ hx (g6.top.trans hx)
    (fun η hη => by
      obtain ⟨q, hq, -, y, hy, e⟩ := acc η hη
      rw [eJ] at hy
      exact ⟨q, hq, y, hy.2, e⟩)
    (fun η hη => hC.land σ₁ hσ₁ x hz.1 (g6.top.trans hx) ⟨σ, ⟨g1.le, g2⟩, hland⟩ η hη)
    (fun ρ hρ q hq e => by
      obtain ⟨q', hq', hqb, x', hx', e'⟩ := acc (q - t) (by linarith [hq.1])
      have hqq : q' < q := by linarith [hq'.2]
      obtain ⟨-, h9⟩ := hcar _ _ _ U U' V₂ J₂ _ A t tb c₂ F₂ Θ₂ θ₂ τ₂ hok₂ hv₂ hA hAh q' ⟨hq'.1, hqb⟩ x' hx' e' 1 one_pos
      obtain ⟨a', b', ha', -, hb', y₂, -, hyN₂, J₃⟩ := h9 N hN
      exact goes_on hA hC.simple ha' hv₂.hi.le J₃ (fun E s₁ => hg y₂ hyN₂ V₂ J₂ E s₁ hVf₂ hV₂) ⟨(hσ₁.1.trans hρ.1).le, hρ.2⟩ ⟨hb'.trans hqq.le, hq.2⟩ e)
  refine joins_of hA ht hv₂.lt hv₂.hi hC.simple h2 ha hbt harc h4 ?_ g1 g2 g4 g5 g6 g7 hr'.2 hl
  rintro _ ⟨q, hq, rfl⟩
  rcases hq.1.eq_or_lt with h | h
  · rw [← h, hx]; exact bl_mem hε
  · exact view_ball hv₂ hV₂ hJ₂ q ⟨h, hq.2⟩

end IGBlueprint.Lib.N72_4Fin.Mg
