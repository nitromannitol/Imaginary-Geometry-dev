import IGBlueprint.Lib.N34_3_Pockets
import IGBlueprint.Lib.N34_3_SepTools
import IGBlueprint.Lib.N29_1SideTranslate

/-! The two gaps cut out of one deck period by a second line map by `exp` onto the
two pockets (Node 34.3, the wide room). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

open IGBlueprint IGBlueprint.Lib.N29_1

/-- A line on the upper side of another has its upper side there as well. -/
theorem lines_order {f g : ℝ → ℂ} (hf : N29_1.ProperLine f) (hg : N29_1.ProperLine g)
    (h : range g ⊆ upSet f) :
    upSet g ⊆ upSet f ∧ downSet f ⊆ downSet g ∧ range f ⊆ downSet g := by
  obtain ⟨-, hfd, hfdis, hfcov, -, hfdc, -, ⟨Yf, hYf⟩, hfr⟩ := hf.sides'
  obtain ⟨hgu, -, hgdis, hgcov, -, -, -, ⟨Yg, hYg⟩, -⟩ := hg.sides'
  have hdown : downSet f ⊆ downSet g := by
    have hsub : downSet f ⊆ upSet g ∪ downSet g := by
      rw [hgcov]
      intro z hz hzg
      exact (disjoint_left.1 hfdis (h hzg)) hz
    have hex : (downSet f ∩ downSet g).Nonempty :=
      ⟨(min Yf Yg : ℝ) * Complex.I, hYf _ (min_le_left _ _), hYg _ (min_le_right _ _)⟩
    exact hfdc.subset_right_of_subset_union hgu hg.sides.2.1 hgdis hsub hex
  have hline : range f ⊆ downSet g := by
    intro z hz
    have hzg : z ∉ range g := fun hzg => by
      have hz' : z ∈ (range f)ᶜ := hfcov ▸ Or.inl (h hzg)
      exact hz' hz
    have hzc : z ∈ upSet g ∪ downSet g := hgcov ▸ hzg
    rcases hzc with hzu | hzd
    · have hcl : z ∈ closure (downSet f) := (hfr hz).2
      obtain ⟨w, hwu, hwd⟩ := mem_closure_iff.1 hcl _ hgu hzu
      exact absurd (hdown hwd) (disjoint_left.1 hgdis hwu)
    · exact hzd
  refine ⟨fun z hz => ?_, hdown, hline⟩
  have hzg : z ∈ (range g)ᶜ := hgcov ▸ Or.inl hz
  have hzf : z ∉ range f := fun hzf => (disjoint_left.1 hgdis hz) (hline hzf)
  have hzc : z ∈ upSet f ∪ downSet f := hfcov ▸ hzf
  rcases hzc with hzu | hzd
  · exact hzu
  · exact absurd (hdown hzd) (disjoint_left.1 hgdis hz)

/-- A line on the lower side of another has its lower side there as well. -/
theorem lines_order' {f g : ℝ → ℂ} (hf : N29_1.ProperLine f) (hg : N29_1.ProperLine g)
    (h : range g ⊆ downSet f) :
    downSet g ⊆ downSet f ∧ upSet f ⊆ upSet g ∧ range f ⊆ upSet g := by
  obtain ⟨hfu, -, hfdis, hfcov, hfuc, -, ⟨Yf, hYf⟩, -, hfr⟩ := hf.sides'
  obtain ⟨-, hgd, hgdis, hgcov, -, -, ⟨Yg, hYg⟩, -, -⟩ := hg.sides'
  have hup : upSet f ⊆ upSet g := by
    have hsub : upSet f ⊆ upSet g ∪ downSet g := by
      rw [hgcov]
      intro z hz hzg
      exact (disjoint_left.1 hfdis hz) (h hzg)
    have hex : (upSet f ∩ upSet g).Nonempty :=
      ⟨(max Yf Yg : ℝ) * Complex.I, hYf _ (le_max_left _ _), hYg _ (le_max_right _ _)⟩
    exact hfuc.subset_left_of_subset_union hg.sides.1 hgd hgdis hsub hex
  have hline : range f ⊆ upSet g := by
    intro z hz
    have hzg : z ∉ range g := fun hzg => by
      have hz' : z ∈ (range f)ᶜ := hfcov ▸ Or.inr (h hzg)
      exact hz' hz
    have hzc : z ∈ upSet g ∪ downSet g := hgcov ▸ hzg
    rcases hzc with hzu | hzd
    · exact hzu
    · have hcl : z ∈ closure (upSet f) := (hfr hz).1
      obtain ⟨w, hwd, hwu⟩ := mem_closure_iff.1 hcl _ hgd hzd
      exact absurd hwd (disjoint_left.1 hgdis (hup hwu))
  refine ⟨fun z hz => ?_, hup, hline⟩
  have hzg : z ∈ (range g)ᶜ := hgcov ▸ Or.inr hz
  have hzf : z ∉ range f := fun hzf => (disjoint_left.1 hgdis (hline hzf)) hz
  have hzc : z ∈ upSet f ∪ downSet f := hfcov ▸ hzf
  rcases hzc with hzu | hzd
  · exact absurd hz (disjoint_left.1 hgdis (hup hzu))
  · exact hzd

/-- The deck translate of a line. -/
def turnLine (f : ℝ → ℂ) (k : ℤ) : ℝ → ℂ := fun t => f t + (k:ℂ) * (fullTurn * Complex.I)

theorem properLine_turn {f : ℝ → ℂ} (hf : N29_1.ProperLine f) (k : ℤ) :
    N29_1.ProperLine (turnLine f k) := by
  have hre : Complex.re ∘ turnLine f k = Complex.re ∘ f := by
    funext t
    simp [turnLine]
  refine ⟨hf.cont.add continuous_const, fun a b h => hf.inj (add_right_cancel h), ?_, ?_⟩
  · rw [hre]
    exact hf.lo
  · rw [hre]
    exact hf.hi

theorem range_turn (f : ℝ → ℂ) (k : ℤ) :
    range (turnLine f k) = (fun z => z + (k:ℂ) * (fullTurn * Complex.I)) '' range f := by
  rw [← range_comp]
  rfl

theorem upSet_turn {f : ℝ → ℂ} (hf : N29_1.ProperLine f) (k : ℤ) (z : ℂ) :
    z + (k:ℂ) * (fullTurn * Complex.I) ∈ upSet (turnLine f k) ↔ z ∈ upSet f :=
  (sides_translate hf (properLine_turn hf k) (range_turn f k) z).1

theorem exp_turn (z : ℂ) (k : ℤ) :
    Complex.exp (z + (k:ℂ) * (fullTurn * Complex.I)) = Complex.exp z := by
  have h : (k:ℂ) * (fullTurn * Complex.I) = (k:ℂ) * (2 * Real.pi * Complex.I) := by
    unfold fullTurn
    push_cast
    ring
  rw [h]
  exact Complex.exp_periodic.int_mul k z

theorem exp_eq_turn {z w : ℂ} (h : Complex.exp z = Complex.exp w) :
    ∃ k : ℤ, z = w + (k:ℂ) * (fullTurn * Complex.I) := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨k, ?_⟩
  rw [hk]
  unfold fullTurn
  push_cast
  ring

/-- `exp` is injective between a line and its first deck translate, when the
translate lies above the line. -/
theorem injOn_exp_gap {f : ℝ → ℂ} (hf : N29_1.ProperLine f)
    (h : range (turnLine f 1) ⊆ upSet f) :
    InjOn Complex.exp (upSet f ∩ downSet (turnLine f 1)) := by
  have h1 := lines_order hf (properLine_turn hf 1) h
  have hstep : ∀ n : ℕ, upSet (turnLine f ((n:ℤ)+1)) ⊆ upSet (turnLine f 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro w hw
      have hn1 := properLine_turn hf ((n:ℤ)+1)
      have hshift : turnLine (turnLine f ((n:ℤ)+1)) 1 = turnLine f (((n+1 : ℕ):ℤ)+1) := by
        funext t
        simp only [turnLine]
        push_cast
        ring
      have hw' : w - ((1:ℤ):ℂ) * (fullTurn * Complex.I) ∈ upSet (turnLine f ((n:ℤ)+1)) := by
        refine (upSet_turn hn1 1 _).1 ?_
        rw [hshift, sub_add_cancel]
        exact hw
      have hw'' := h1.1 (ih hw')
      have := (upSet_turn hf 1 _).2 hw''
      rwa [sub_add_cancel] at this
  have main : ∀ z ∈ upSet f ∩ downSet (turnLine f 1), ∀ k : ℤ, 0 < k →
      z + (k:ℂ) * (fullTurn * Complex.I) ∈ upSet f ∩ downSet (turnLine f 1) → False := by
    intro z hz k hk hz'
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = (n:ℤ)+1 := ⟨(k-1).toNat, by omega⟩
    have hup := hstep n ((upSet_turn hf ((n:ℤ)+1) z).2 hz.1)
    exact disjoint_left.1 (properLine_turn hf 1).sides.2.2.1 hup hz'.2
  intro z hz w hw he
  obtain ⟨k, hk⟩ := exp_eq_turn he
  rcases lt_trichotomy k 0 with h0 | h0 | h0
  · refine (main z hz (-k) (by omega) ?_).elim
    have e : z + ((-k : ℤ):ℂ) * (fullTurn * Complex.I) = w := by
      rw [hk]
      push_cast
      ring
    rw [e]
    exact hw
  · rw [hk, h0]
    simp
  · refine (main w hw k h0 ?_).elim
    rw [← hk]
    exact hz

/-- The image of a proper log line under `exp`, together with zero, is closed. -/
theorem isClosed_exp_line {f : ℝ → ℂ} (hf : N29_1.ProperLine f) :
    IsClosed (insert (0:ℂ) (range (Complex.exp ∘ f))) := by
  refine isClosed_of_closure_subset fun w hw => ?_
  by_cases h0 : w = 0
  · exact Or.inl h0
  refine Or.inr ?_
  have hn : 0 < ‖w‖ := norm_pos_iff.2 h0
  obtain ⟨a, ha⟩ := eventually_atBot.1
    (hf.lo.eventually (eventually_le_atBot (Real.log (‖w‖/2))))
  obtain ⟨b, hb⟩ := eventually_atTop.1
    (hf.hi.eventually (eventually_ge_atTop (Real.log (2*‖w‖))))
  have hW : {u : ℂ | ‖w‖/2 < ‖u‖ ∧ ‖u‖ < 2*‖w‖} ∈ 𝓝 w :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).mem_nhds
        ⟨show ‖w‖/2 < ‖w‖ by linarith, show ‖w‖ < 2*‖w‖ by linarith⟩
  have hK : IsCompact ((Complex.exp ∘ f) '' Icc a b) :=
    isCompact_Icc.image (Complex.continuous_exp.comp hf.cont)
  have hcl : w ∈ closure ((Complex.exp ∘ f) '' Icc a b) := by
    refine mem_closure_iff_nhds.2 fun V hV => ?_
    obtain ⟨u, ⟨hu1, hu2⟩, hu3⟩ := mem_closure_iff_nhds.1 hw _ (inter_mem hV hW)
    rcases hu3 with rfl | ⟨t, rfl⟩
    · have := hu2.1
      rw [norm_zero] at this
      exact absurd this (by linarith)
    refine ⟨_, hu1, t, ⟨?_, ?_⟩, rfl⟩
    · by_contra hta
      have h1 := Real.exp_le_exp.2 (ha t (le_of_lt (not_le.1 hta)))
      rw [Real.exp_log (half_pos hn)] at h1
      have h2 : ‖(Complex.exp ∘ f) t‖ = Real.exp ((Complex.re ∘ f) t) := Complex.norm_exp _
      linarith [hu2.1]
    · by_contra htb
      have h1 := Real.exp_le_exp.2 (hb t (le_of_lt (not_le.1 htb)))
      rw [Real.exp_log (mul_pos two_pos hn)] at h1
      have h2 : ‖(Complex.exp ∘ f) t‖ = Real.exp ((Complex.re ∘ f) t) := Complex.norm_exp _
      linarith [hu2.2]
  rw [hK.isClosed.closure_eq] at hcl
  obtain ⟨t, -, ht⟩ := hcl
  exact ⟨t, ht⟩

/-- A part of a gap between two lines is closed under `exp` off the two images. -/
theorem exp_gap_closure {f g : ℝ → ℂ} (hf : N29_1.ProperLine f) (hg : N29_1.ProperLine g)
    {Sf Sg : Set ℂ} (hSf : Sf = upSet f ∨ Sf = downSet f)
    (hSg : Sg = upSet g ∨ Sg = downSet g) {w : ℂ} (hw : w ∈ closure (Complex.exp '' (Sf ∩ Sg)))
    (h0 : w ≠ 0) (hwf : w ∉ range (Complex.exp ∘ f)) (hwg : w ∉ range (Complex.exp ∘ g)) :
    w ∈ Complex.exp '' (Sf ∩ Sg) := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ, Complex.exp ζ = w := ⟨Complex.log w, Complex.exp_log h0⟩
  have hO : IsOpen ((insert (0:ℂ) (range (Complex.exp ∘ f)) ∪
      insert (0:ℂ) (range (Complex.exp ∘ g)))ᶜ) :=
    ((isClosed_exp_line hf).union (isClosed_exp_line hg)).isOpen_compl
  have hwO : w ∈ (insert (0:ℂ) (range (Complex.exp ∘ f)) ∪
      insert (0:ℂ) (range (Complex.exp ∘ g)))ᶜ := by
    rintro ((h | h) | (h | h))
    exacts [h0 h, hwf h, h0 h, hwg h]
  have hζO : Complex.exp ⁻¹' (insert (0:ℂ) (range (Complex.exp ∘ f)) ∪
      insert (0:ℂ) (range (Complex.exp ∘ g)))ᶜ ∈ 𝓝 ζ :=
    Complex.continuous_exp.continuousAt.preimage_mem_nhds (hζ.symm ▸ hO.mem_nhds hwO)
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.1 hζO
  have hW : Complex.exp '' Metric.ball ζ r ∈ 𝓝 w :=
    hζ ▸ (Complex.isOpenMap_exp _ Metric.isOpen_ball).mem_nhds
      (mem_image_of_mem _ (Metric.mem_ball_self hr))
  obtain ⟨u, ⟨x, hx, hxu⟩, ⟨v, hv, hvu⟩⟩ := mem_closure_iff_nhds.1 hw _ hW
  obtain ⟨k, hk⟩ := exp_eq_turn (hxu.trans hvu.symm)
  set B : Set ℂ := (fun z => z - (k:ℂ) * (fullTurn * Complex.I)) '' Metric.ball ζ r with hB
  have hBp : IsPreconnected B := (convex_ball ζ r).isPreconnected.image _
    (continuous_id.sub continuous_const).continuousOn
  have hvB : v ∈ B := ⟨x, hx, by rw [hk]; exact add_sub_cancel_right _ _⟩
  have hζB : ζ - (k:ℂ) * (fullTurn * Complex.I) ∈ B := ⟨ζ, Metric.mem_ball_self hr, rfl⟩
  have hBexp : ∀ p ∈ B, Complex.exp p ∉ range (Complex.exp ∘ f) ∧
      Complex.exp p ∉ range (Complex.exp ∘ g) := by
    rintro _ ⟨y, hy, rfl⟩
    have he : Complex.exp (y - (k:ℂ) * (fullTurn * Complex.I)) = Complex.exp y := by
      have := exp_turn (y - (k:ℂ) * (fullTurn * Complex.I)) k
      rw [sub_add_cancel] at this
      exact this.symm
    have h := hrsub hy
    refine ⟨fun hh => h (Or.inl (Or.inr ?_)), fun hh => h (Or.inr (Or.inr ?_))⟩
    · rwa [he] at hh
    · rwa [he] at hh
  have side : ∀ (l : ℝ → ℂ), N29_1.ProperLine l → (∀ p ∈ B, p ∉ range l) → ∀ S : Set ℂ,
      (S = upSet l ∨ S = downSet l) → v ∈ S → B ⊆ S := by
    intro l hl hoff S hS hvS
    obtain ⟨hu, hd, hdis, hcov, -⟩ := hl.sides
    have hsub : B ⊆ upSet l ∪ downSet l := fun p hp => hcov.symm ▸ hoff p hp
    rcases hS with rfl | rfl
    · exact hBp.subset_left_of_subset_union hu hd hdis hsub ⟨v, hvB, hvS⟩
    · exact hBp.subset_right_of_subset_union hu hd hdis hsub ⟨v, hvB, hvS⟩
  have hBf := side f hf (fun p hp ⟨t, ht⟩ => (hBexp p hp).1 ⟨t, congrArg Complex.exp ht⟩) Sf hSf hv.1
  have hBg := side g hg (fun p hp ⟨t, ht⟩ => (hBexp p hp).2 ⟨t, congrArg Complex.exp ht⟩) Sg hSg hv.2
  refine ⟨_, ⟨hBf hζB, hBg hζB⟩, ?_⟩
  have := exp_turn (ζ - (k:ℂ) * (fullTurn * Complex.I)) k
  rw [sub_add_cancel] at this
  rw [← this, hζ]

/-- **The two gaps are the two pockets.** `β` lies between `α` and its first deck
translate; the two branches are the `exp` images of the two lines, moved to `z`. -/
theorem gap_pockets {α β : ℝ → ℂ} (hα : N29_1.ProperLine α) (hβ : N29_1.ProperLine β)
    (hup : range β ⊆ upSet α) (hdn : range β ⊆ downSet (turnLine α 1))
    (z : ℂ) (A B : Curve)
    (hAt : A.trace = insert (pt z) (insert pole (range fun t => pt (Complex.exp (α t) + z))))
    (hBt : B.trace = insert (pt z) (insert pole (range fun t => pt (Complex.exp (β t) + z))))
    {U V : Set Sph} (hUo : IsOpen U) (hVo : IsOpen V) (hUc : IsConnected U)
    (hVc : IsConnected V) (hdis : Disjoint U V) (hun : U ∪ V = (A.trace ∪ B.trace)ᶜ) :
    (((fun w => pt (Complex.exp w + z)) '' (upSet α ∩ downSet β) = U ∧
        (fun w => pt (Complex.exp w + z)) '' (upSet β ∩ downSet (turnLine α 1)) = V) ∨
      ((fun w => pt (Complex.exp w + z)) '' (upSet α ∩ downSet β) = V ∧
        (fun w => pt (Complex.exp w + z)) '' (upSet β ∩ downSet (turnLine α 1)) = U)) ∧
    IsConnected (upSet α ∩ downSet β) ∧
    IsConnected (upSet β ∩ downSet (turnLine α 1)) ∧
    InjOn Complex.exp (upSet α ∩ downSet (turnLine α 1)) := by
  set α' := turnLine α 1 with hα'
  have hαt : N29_1.ProperLine α' := properLine_turn hα 1
  have hβα := lines_order hα hβ hup
  have hα'β := lines_order' hαt hβ hdn
  have hturn : range α' ⊆ upSet α := hα'β.2.2.trans hβα.1
  have hinj : InjOn Complex.exp (upSet α ∩ downSet α') := injOn_exp_gap hα hturn
  set G : Set ℂ := upSet α ∩ downSet β with hG
  set G' : Set ℂ := upSet β ∩ downSet α' with hG'
  have hGΓ : G ⊆ upSet α ∩ downSet α' := fun w hw => ⟨hw.1, hα'β.1 hw.2⟩
  have hG'Γ : G' ⊆ upSet α ∩ downSet α' := fun w hw => ⟨hβα.1 hw.1, hw.2⟩
  have hGo : IsOpen G := hα.sides.1.inter hβ.sides.2.1
  have hG'o : IsOpen G' := hβ.sides.1.inter hαt.sides.2.1
  have hGne : G.Nonempty := by
    have hp : α 0 ∈ downSet β := hβα.2.2 ⟨0, rfl⟩
    have hc : α 0 ∈ closure (upSet α) := (hα.sides'.2.2.2.2.2.2.2.2 ⟨0, rfl⟩).1
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hc _ hβ.sides.2.1 hp
    exact ⟨w, hw2, hw1⟩
  have hG'ne : G'.Nonempty := by
    have hp : β 0 ∈ downSet α' := hdn ⟨0, rfl⟩
    have hc : β 0 ∈ closure (upSet β) := (hβ.sides'.2.2.2.2.2.2.2.2 ⟨0, rfl⟩).1
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hc _ hαt.sides.2.1 hp
    exact ⟨w, hw2, hw1⟩
  set E : ℂ → Sph := fun w => pt (Complex.exp w + z) with hE
  have hptinj : Function.Injective (pt : ℂ → Sph) := OnePoint.coe_injective
  have hEo : ∀ S : Set ℂ, IsOpen S → IsOpen (E '' S) := fun S hS => by
    have e : E '' S = pt '' ((fun x => x + z) '' (Complex.exp '' S)) := by
      rw [image_image, image_image]
    rw [e]
    exact OnePoint.isOpenMap_coe _
      ((Homeomorph.addRight z).isOpenMap _ (Complex.isOpenMap_exp _ hS))
  have hαexp : range (turnLine α 1) = range α' := rfl
  have hexpα' : ∀ t, Complex.exp (α' t) = Complex.exp (α t) := fun t => exp_turn (α t) 1
  -- the two images avoid the branches
  have off : ∀ (l : ℝ → ℂ), N29_1.ProperLine l → ∀ w : ℂ, w ∈ upSet α ∩ downSet α' →
      (∀ t, Complex.exp w = Complex.exp (l t) → False) → E w ∉ (A.trace ∪ B.trace) →
      True := fun _ _ _ _ _ _ => trivial
  have hcl : ∀ w, w ∈ upSet α ∩ downSet α' → ∀ t, Complex.exp w ≠ Complex.exp (α t) := by
    intro w hw t he
    obtain ⟨k, hk⟩ := exp_eq_turn he
    rcases le_or_gt k 0 with h0 | h0
    · -- the translate of `α` by `k ≤ 0` lies on or below `α`
      have hlow : ∀ n : ℕ, α t + ((-(n:ℤ) : ℤ):ℂ) * (fullTurn * Complex.I) ∉ upSet α := by
        intro n
        induction n with
        | zero =>
          simp only [CharP.cast_eq_zero, neg_zero, Int.cast_zero, zero_mul, add_zero]
          intro h
          have : α t ∈ (range α)ᶜ := hα.sides.2.2.2.1 ▸ Or.inl h
          exact this ⟨t, rfl⟩
        | succ n ih =>
          intro h
          have h1 := (upSet_turn hα 1 _).2 h
          have h2 := hβα.1 (hα'β.2.1 h1)
          have e : α t + ((-((n+1 : ℕ):ℤ) : ℤ):ℂ) * (fullTurn * Complex.I) +
              ((1:ℤ):ℂ) * (fullTurn * Complex.I) =
              α t + ((-(n:ℤ) : ℤ):ℂ) * (fullTurn * Complex.I) := by
            push_cast
            ring
          rw [e] at h2
          exact ih h2
      obtain ⟨n, hn⟩ : ∃ n : ℕ, k = -(n:ℤ) := ⟨(-k).toNat, by omega⟩
      apply hlow n
      rw [← hn, ← hk]
      exact hw.1
    · -- the translate of `α` by `k ≥ 1` lies on or above `α'`
      have hhigh : ∀ n : ℕ, α t + (((n:ℤ)+1 : ℤ):ℂ) * (fullTurn * Complex.I) ∉ downSet α' := by
        intro n
        induction n with
        | zero =>
          intro h
          have : α' t ∈ (range α')ᶜ := hαt.sides.2.2.2.1 ▸ Or.inr (by
            have e : α t + (((0:ℕ):ℤ)+1 : ℤ) * (fullTurn * Complex.I) = α' t := by
              simp [hα', turnLine]
            rw [e] at h
            exact h)
          exact this ⟨t, rfl⟩
        | succ n ih =>
          intro h
          have h1 : α t + (((n:ℤ)+1 : ℤ):ℂ) * (fullTurn * Complex.I) ∈ downSet α := by
            have hs := sides_translate hα hαt (range_turn α 1)
              (α t + (((n:ℤ)+1 : ℤ):ℂ) * (fullTurn * Complex.I))
            refine hs.2.1 ?_
            have e : α t + (((n:ℤ)+1 : ℤ):ℂ) * (fullTurn * Complex.I) +
                ((1:ℤ):ℂ) * (fullTurn * Complex.I) =
                α t + ((((n+1:ℕ):ℤ)+1 : ℤ):ℂ) * (fullTurn * Complex.I) := by
              push_cast
              ring
            rw [e]
            exact h
          exact ih (hα'β.1 (hβα.2.1 h1))
      obtain ⟨n, hn⟩ : ∃ n : ℕ, k = (n:ℤ)+1 := ⟨(k-1).toNat, by omega⟩
      apply hhigh n
      rw [← hn, ← hk]
      exact hw.2
  have hcb : ∀ w, w ∈ upSet α ∩ downSet α' → w ∉ range β → ∀ t,
      Complex.exp w ≠ Complex.exp (β t) := by
    intro w hw hwβ t he
    obtain ⟨k, hk⟩ := exp_eq_turn he
    have hb : β t ∈ upSet α ∩ downSet α' := ⟨hup ⟨t, rfl⟩, hdn ⟨t, rfl⟩⟩
    have : w = β t := hinj hw hb he
    exact hwβ ⟨t, this.symm⟩
  have hoff : ∀ w ∈ upSet α ∩ downSet α', w ∉ range β → E w ∈ (A.trace ∪ B.trace)ᶜ := by
    intro w hw hwβ h
    have hz0 : E w ≠ pt z := fun h' => by
      have := hptinj h'
      exact Complex.exp_ne_zero w (add_right_cancel (this.trans (zero_add z).symm))
    have hp0 : E w ≠ pole := OnePoint.coe_ne_infty _
    rcases h with h | h
    · rw [hAt] at h
      rcases h with h | h | ⟨t, ht⟩
      exacts [hz0 h, hp0 h, hcl w hw t (add_right_cancel (hptinj ht)).symm]
    · rw [hBt] at h
      rcases h with h | h | ⟨t, ht⟩
      exacts [hz0 h, hp0 h, hcb w hw hwβ t (add_right_cancel (hptinj ht)).symm]
  have hGoff : E '' G ⊆ U ∪ V := by
    rintro _ ⟨w, hw, rfl⟩
    refine hun.symm ▸ hoff w (hGΓ hw) fun h => ?_
    have : w ∈ (range β)ᶜ := hβ.sides.2.2.2.1 ▸ Or.inr hw.2
    exact this h
  have hG'off : E '' G' ⊆ U ∪ V := by
    rintro _ ⟨w, hw, rfl⟩
    refine hun.symm ▸ hoff w (hG'Γ hw) fun h => ?_
    have : w ∈ (range β)ᶜ := hβ.sides.2.2.2.1 ▸ Or.inl hw.1
    exact this h
  -- the two images are closed off the branches
  have hclosed : ∀ (f g : ℝ → ℂ), N29_1.ProperLine f → N29_1.ProperLine g → ∀ Sf Sg : Set ℂ,
      (Sf = upSet f ∨ Sf = downSet f) → (Sg = upSet g ∨ Sg = downSet g) →
      (∀ t, pt (Complex.exp (f t) + z) ∈ A.trace ∪ B.trace) →
      (∀ t, pt (Complex.exp (g t) + z) ∈ A.trace ∪ B.trace) →
      ∀ x ∈ closure (E '' (Sf ∩ Sg)), x ∈ U ∪ V → x ∈ E '' (Sf ∩ Sg) := by
    intro f g hf hg Sf Sg hSf hSg htf htg x hx hxUV
    rw [hun] at hxUV
    have hxp : x ≠ pole := fun h => hxUV (Or.inl (by
      rw [hAt, h]
      exact Or.inr (Or.inl rfl)))
    obtain ⟨y, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hxp
    have hyz : y - z ≠ 0 := fun h => hxUV (Or.inl (by
      rw [hAt, sub_eq_zero.1 h]
      exact Or.inl rfl))
    have hy : y - z ∈ closure (Complex.exp '' (Sf ∩ Sg)) := by
      refine mem_closure_iff_nhds.2 fun W hW => ?_
      have hW' : pt '' ((fun x => x + z) '' W) ∈ 𝓝 (pt y) := by
        have h1 : (fun x => x + z) '' W ∈ 𝓝 y := by
          have h2 := (Homeomorph.addRight z).isOpenMap.image_mem_nhds (x := y - z) hW
          change (fun x => x + z) '' W ∈ 𝓝 (y - z + z) at h2
          rwa [sub_add_cancel] at h2
        exact OnePoint.isOpenEmbedding_coe.isOpenMap.image_mem_nhds h1
      obtain ⟨p, ⟨q, ⟨a, ha, haq⟩, hqp⟩, ⟨b, hb, hbp⟩⟩ := mem_closure_iff_nhds.1 hx _ hW'
      have he : Complex.exp b + z = a + z := by
        have := hbp.trans hqp.symm
        rw [← haq] at this
        exact hptinj this
      exact ⟨a, ha, b, hb, add_right_cancel he⟩
    have hoffline : ∀ (l : ℝ → ℂ), (∀ t, pt (Complex.exp (l t) + z) ∈ A.trace ∪ B.trace) →
        y - z ∉ range (Complex.exp ∘ l) := by
      rintro l hl ⟨t, ht⟩
      have h := hl t
      have e : Complex.exp (l t) + z = y := by
        have : Complex.exp (l t) = y - z := ht
        rw [this, sub_add_cancel]
      rw [e] at h
      exact hxUV h
    obtain ⟨w, hw, hwy⟩ := exp_gap_closure hf hg hSf hSg hy hyz (hoffline f htf) (hoffline g htg)
    refine ⟨w, hw, ?_⟩
    change pt (Complex.exp w + z) = pt y
    rw [hwy, sub_add_cancel]
  have htα : ∀ t, pt (Complex.exp (α t) + z) ∈ A.trace ∪ B.trace := fun t =>
    Or.inl (by rw [hAt]; exact Or.inr (Or.inr ⟨t, rfl⟩))
  have htα' : ∀ t, pt (Complex.exp (α' t) + z) ∈ A.trace ∪ B.trace := fun t => by
    rw [hexpα']
    exact htα t
  have htβ : ∀ t, pt (Complex.exp (β t) + z) ∈ A.trace ∪ B.trace := fun t =>
    Or.inr (by rw [hBt]; exact Or.inr (Or.inr ⟨t, rfl⟩))
  have hcG := hclosed α β hα hβ (upSet α) (downSet β) (Or.inl rfl) (Or.inr rfl) htα htβ
  have hcG' := hclosed β α' hβ hαt (upSet β) (downSet α') (Or.inl rfl) (Or.inr rfl) htβ htα'
  -- a relatively clopen set in two connected open pockets
  have pick : ∀ S : Set Sph, IsOpen S → S.Nonempty → S ⊆ U ∪ V →
      (∀ x ∈ closure S, x ∈ U ∪ V → x ∈ S) → (U ⊆ S ∨ V ⊆ S) := by
    intro S hSo hSne hSsub hScl
    have one : ∀ W : Set Sph, IsOpen W → IsConnected W → W ⊆ U ∪ V → (W ∩ S).Nonempty →
        W ⊆ S := by
      intro W hWo hWc hWsub hWS
      have h1 : W ⊆ S ∪ (closure S)ᶜ := fun x hx => by
        by_cases h : x ∈ closure S
        · exact Or.inl (hScl x h (hWsub hx))
        · exact Or.inr h
      exact hWc.isPreconnected.subset_left_of_subset_union hSo isClosed_closure.isOpen_compl
        (disjoint_compl_right.mono_left subset_closure) h1 hWS
    obtain ⟨x, hx⟩ := hSne
    rcases hSsub hx with h | h
    · exact Or.inl (one U hUo hUc subset_union_left ⟨x, h, hx⟩)
    · exact Or.inr (one V hVo hVc subset_union_right ⟨x, h, hx⟩)
  have hGG' : Disjoint (E '' G) (E '' G') := by
    rw [disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
    have he' : Complex.exp b = Complex.exp a := add_right_cancel (hptinj he)
    have : b = a := hinj (hG'Γ hb) (hGΓ ha) he'
    exact disjoint_left.1 hβ.sides.2.2.1 (this ▸ hb.1) ha.2
  have p1 := pick (E '' G) (hEo G hGo) (hGne.image _) hGoff hcG
  have p2 := pick (E '' G') (hEo G' hG'o) (hG'ne.image _) hG'off hcG'
  have excl : ∀ (W : Set Sph), IsConnected W → W ⊆ E '' G → W ⊆ E '' G' → False := by
    intro W hW h1 h2
    obtain ⟨x, hx⟩ := hW.nonempty
    exact disjoint_left.1 hGG' (h1 hx) (h2 hx)
  have eq_of : ∀ (S S' W W' : Set Sph), S ⊆ W ∪ W' → Disjoint S S' → W ⊆ S → W' ⊆ S' →
      S = W := by
    intro S S' W W' hsub hd h1 h2
    refine Subset.antisymm (fun x hx => ?_) h1
    rcases hsub hx with h | h
    · exact h
    · exact absurd (h2 h) (disjoint_left.1 hd hx)
  have halves : (E '' G = U ∧ E '' G' = V) ∨ (E '' G = V ∧ E '' G' = U) := by
    rcases p1 with h1 | h1 <;> rcases p2 with h2 | h2
    · exact (excl U hUc h1 h2).elim
    · exact Or.inl ⟨eq_of _ _ U V hGoff hGG' h1 h2,
        eq_of _ _ V U (hG'off.trans (union_comm U V).subset) hGG'.symm h2 h1⟩
    · exact Or.inr ⟨eq_of _ _ V U (hGoff.trans (union_comm U V).subset) hGG' h1 h2,
        eq_of _ _ U V hG'off hGG'.symm h2 h1⟩
    · exact (excl V hVc h1 h2).elim
  have conn : ∀ (S : Set ℂ), IsOpen S → S ⊆ upSet α ∩ downSet α' →
      IsConnected (E '' S) → IsConnected S := by
    intro S hSo hSΓ hS
    have h1 : IsConnected (Complex.exp '' S) := by
      have e : Complex.exp '' S = (fun x : Sph => value x - z) '' (E '' S) := by
        rw [image_image]
        refine image_congr fun w _ => ?_
        change Complex.exp w = value (pt (Complex.exp w + z)) - z
        rw [show value (pt (Complex.exp w + z)) = Complex.exp w + z from rfl,
          add_sub_cancel_right]
      rw [e]
      refine hS.image _ fun x hx => ?_
      obtain ⟨w, -, rfl⟩ := hx
      exact ((N4_5.continuousAt_value (OnePoint.coe_ne_infty _)).sub
        continuousAt_const).continuousWithinAt
    exact connected_of_bijOn_exp hSo
      ⟨mapsTo_image _ _, fun a ha b hb h => hinj (hSΓ ha) (hSΓ hb) h, surjOn_image _ _⟩ h1
  refine ⟨halves, ?_, ?_, hinj⟩
  · refine conn G hGo hGΓ ?_
    rcases halves with ⟨h, -⟩ | ⟨h, -⟩
    exacts [h ▸ hUc, h ▸ hVc]
  · refine conn G' hG'o hG'Γ ?_
    rcases halves with ⟨-, h⟩ | ⟨-, h⟩
    exacts [h ▸ hVc, h ▸ hUc]

end IGBlueprint.Lib.N34_3
