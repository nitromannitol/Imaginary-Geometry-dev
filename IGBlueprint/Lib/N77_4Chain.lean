import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.Lib.N29_1W
import IGBlueprint.Lib.N4_3Rep

/-!
77.4, joining crossing arcs (IG.tex, lem:openprop, the deformation on arcs): any two good pairs are
joined by changing one arc at a time, keeping the ends. The planar lemma (an arc strictly between two disjoint closed
half-strip sets) is taken as a hypothesis. The next `r`-arc lies between the previous one and its
translates and between two translates of the target; a notch at each end keeps it off its own
translate, and lets it keep the end of the previous arc.
-/

set_option autoImplicit false
open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N77_4Chain
open IGBlueprint IGBlueprint.Lib.N29_1

noncomputable section

/-- The arc in logarithmic coordinates, continued by horizontal rays. -/
def xline (m : ℝ) (A : Curve) : Passage :=
  ⟨univ, fun t => if t < 0 then value A.start+t else if t ≤ 1 then value (A.run t)
    else value A.finish+(t-1 : ℝ), 0, m⟩

def oneEdge (m : ℝ) : Set Sph := pt '' {z : ℂ | z.re = m}
def strip (m : ℝ) : Set Sph := pt '' {z : ℂ | z.re ∈ Ioo 0 m}
def start (a b : ℝ) (s : Bool) : Sph := pt (((if s then b else a : ℝ) : ℂ) * Complex.I)

/-- A lift moved by `i` turns (the words of `Passage.translate`, without its module). -/
def tr (a : Passage) (i : ℤ) : Passage := {a with pos := deck i ∘ a.pos}

/-- One lift below another (the words of `Passage.lower`). -/
def low (a b : Passage) : Prop :=
  a.below ⊆ b.below ∧ b.above ⊆ a.above ∧
    range a.pos ⊆ closure b.below ∧ range b.pos ⊆ closure a.above

/-- The conditions of a crossing pair except the places of landing. -/
def Ordered (m a b : ℝ) (A : (Curve × Curve)) : Prop :=
  let p := xline m A.1
  let q := xline m A.2
  (∀ s : Bool, let B := if s then A.2 else A.1
    B.Simple ∧ B.start = start a b s ∧ B.finish ∈ oneEdge m ∧
      B.trace ⊆ closure (strip m) ∧ B.firstTime (oneEdge m) = 1 ∧
      ∀ j : ℤ, ∀ e : Bool, pt (deck j (value (start a b e))) ∉ B.openTrace) ∧
  Disjoint (A.1.trace \ {A.1.start})
    (pt '' (fun y : ℝ => (y : ℂ)*Complex.I) '' Icc (b-fullTurn) b) ∧
  (∀ j : ℤ, let C := tr p j
             let D := tr q j
             low C D ∧ low D (tr p (j+1)) ∧
               ¬ C.sharedAny D ∧ ¬ D.sharedAny (tr p (j+1)))

/-- A crossing pair with open traces in the open strip and off all translates of each other. -/
def Good (m a b : ℝ) (E : Bool → Set Sph) (A : Curve × Curve) : Prop :=
  (Ordered m a b A ∧ A.1.finish ∈ E false ∧ A.2.finish ∈ E true) ∧
    A.1.openTrace ⊆ strip m ∧ A.2.openTrace ⊆ strip m ∧
    ∀ j : ℤ, Disjoint A.1.openTrace (atInfinity (deck j) '' A.2.openTrace)

/-! ## Lines of the strip -/

/-- A proper line which is a horizontal ray at height `h` on the left and at height `e` on the right. -/
structure Line (m : ℝ) (f : ℝ → ℂ) (h e : ℝ) : Prop where
  proper : ProperLine f
  left : ∀ t : ℝ, t ≤ 0 → f t = (h : ℂ) * Complex.I + (t : ℂ)
  right : ∀ t : ℝ, 1 ≤ t → f t = (m : ℂ) + (e : ℂ) * Complex.I + ((t-1 : ℝ) : ℂ)
  mid : ∀ t ∈ Ioo (0:ℝ) 1, (f t).re ∈ Ioo 0 m

def D (j : ℤ) (f : ℝ → ℂ) : ℝ → ℂ := deck j ∘ f

/-- `f` lies under `g`. -/
def Lt (f g : ℝ → ℂ) : Prop := range f ⊆ downSet g

theorem deck_re (k : ℤ) (w : ℂ) : (deck k w).re = w.re := by simp [deck]
theorem deck_im (k : ℤ) (w : ℂ) : (deck k w).im = w.im + fullTurn * k := by simp [deck]
theorem deck_zero (w : ℂ) : deck 0 w = w := by simp [deck]
theorem deck_deck (j k : ℤ) (w : ℂ) : deck j (deck k w) = deck (j+k) w := by
  simp only [deck]; push_cast; ring
theorem cont_deck (j : ℤ) : Continuous (deck j) := by
  unfold deck; exact continuous_id.add continuous_const
theorem D_D (j k : ℤ) (f : ℝ → ℂ) : D j (D k f) = D (j+k) f := by
  funext t; exact deck_deck j k (f t)
theorem D_zero (f : ℝ → ℂ) : D 0 f = f := by funext t; exact deck_zero (f t)

theorem fullTurn_pos : 0 < fullTurn := by unfold fullTurn; positivity
theorem one_lt_half : (4:ℝ) < fullTurn := by
  unfold fullTurn; linarith [Real.pi_gt_three]

theorem Line.translate {m : ℝ} {f : ℝ → ℂ} {h e : ℝ} (hf : Line m f h e) (j : ℤ) :
    Line m (D j f) (h + fullTurn * j) (e + fullTurn * j) where
  proper :=
    { cont := (cont_deck j).comp hf.proper.cont
      inj := fun x y hxy => hf.proper.inj (add_right_cancel (b := fullTurn * j * Complex.I) hxy)
      lo := by
        have : Complex.re ∘ D j f = Complex.re ∘ f := by funext t; exact deck_re j (f t)
        rw [this]; exact hf.proper.lo
      hi := by
        have : Complex.re ∘ D j f = Complex.re ∘ f := by funext t; exact deck_re j (f t)
        rw [this]; exact hf.proper.hi }
  left t ht := by
    change deck j (f t) = _
    rw [hf.left t ht]; unfold deck; push_cast; ring
  right t ht := by
    change deck j (f t) = _
    rw [hf.right t ht]; unfold deck; push_cast; ring
  mid t ht := by
    change (deck j (f t)).re ∈ _
    rw [deck_re]; exact hf.mid t ht

theorem Line.zero {m : ℝ} {f : ℝ → ℂ} {h e : ℝ} (hf : Line m f h e) : f 0 = (h:ℂ) * Complex.I := by
  rw [hf.left 0 le_rfl]; simp

theorem Line.one {m : ℝ} {f : ℝ → ℂ} {h e : ℝ} (hf : Line m f h e) :
    f 1 = (m:ℂ) + (e:ℂ) * Complex.I := by
  rw [hf.right 1 le_rfl]; simp

/-- The point of a line at a given real part outside the strip. -/
theorem Line.cases {m : ℝ} {f : ℝ → ℂ} {h e : ℝ} (hf : Line m f h e) (hm : 0 < m) (t : ℝ) :
    (t ≤ 0 ∧ (f t).re = t ∧ (f t).im = h) ∨ (1 ≤ t ∧ (f t).re = m + (t-1) ∧ (f t).im = e) ∨
      (t ∈ Ioo (0:ℝ) 1 ∧ (f t).re ∈ Ioo 0 m) := by
  rcases le_or_gt t 0 with h0 | h0
  · refine Or.inl ⟨h0, ?_, ?_⟩ <;> rw [hf.left t h0] <;> simp
  rcases le_or_gt 1 t with h1 | h1
  · refine Or.inr (Or.inl ⟨h1, ?_, ?_⟩) <;> rw [hf.right t h1] <;> simp
  · exact Or.inr (Or.inr ⟨⟨h0, h1⟩, hf.mid t ⟨h0, h1⟩⟩)

theorem Line.disj {m : ℝ} {f g : ℝ → ℂ} {h e h' e' : ℝ} (hf : Line m f h e) (hg : Line m g h' e')
    (hm : 0 < m) (hh : h ≠ h') (he : e ≠ e') (hmid : Disjoint (f '' Ioo 0 1) (g '' Ioo 0 1)) :
    Disjoint (range f) (range g) := by
  rw [disjoint_left]
  rintro z ⟨t, rfl⟩ ⟨u, hu⟩
  have hre := congrArg Complex.re hu
  have him := congrArg Complex.im hu
  rcases hf.cases hm t with ⟨ht, a1, a2⟩ | ⟨ht, a1, a2⟩ | ⟨ht, a1⟩ <;>
    rcases hg.cases hm u with ⟨hu', b1, b2⟩ | ⟨hu', b1, b2⟩ | ⟨hu', b1⟩
  · exact hh (by rw [← a2, ← b2, him])
  · linarith
  · linarith [b1.1]
  · linarith
  · exact he (by rw [← a2, ← b2, him])
  · linarith [b1.2]
  · linarith [a1.1]
  · linarith [a1.2]
  · exact disjoint_left.1 hmid ⟨t, ht, rfl⟩ ⟨u, hu', hu⟩

theorem lines_lower {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g)
    (hd : Disjoint (range f) (range g)) (M a b : ℝ)
    (hfr : ∀ t, M < (f t).re → (f t).im = a) (hgr : ∀ t, M < (g t).re → (g t).im = b) (hab : a < b) :
    downSet f ⊆ downSet g ∧ upSet g ⊆ upSet f ∧ range f ⊆ downSet g ∧ range g ⊆ upSet f := by
  have at_re : ∀ {k : ℝ → ℂ}, ProperLine k → ∀ x : ℝ, ∃ t, (k t).re = x := by
    intro k hk x
    obtain ⟨t₁, h₁⟩ := (hk.lo.eventually (eventually_lt_atBot x)).exists
    obtain ⟨t₂, h₂⟩ := (hk.hi.eventually (eventually_gt_atTop x)).exists
    obtain ⟨t, ht⟩ := intermediate_value_univ t₁ t₂ (Complex.continuous_re.comp hk.cont)
      ⟨le_of_lt h₁, le_of_lt h₂⟩
    exact ⟨t, ht⟩
  obtain ⟨t0, ht0⟩ := at_re hf (M+1)
  obtain ⟨u0, hu0⟩ := at_re hg (M+1)
  have ha : (f t0).im = a := hfr t0 (by rw [ht0]; linarith)
  have hb : (g u0).im = b := hgr u0 (by rw [hu0]; linarith)
  have hq : g u0 ∈ upSet f := by
    refine hf.mem_upSet_of_ray fun t ht ⟨v, hv⟩ => ?_
    have hre : (f v).re = M+1 := by rw [hv]; simp [hu0]
    have him := hfr v (by rw [hre]; linarith)
    rw [hv] at him
    simp [hb] at him
    linarith
  have hp : f t0 ∈ downSet g := by
    refine hg.mem_downSet_of_ray fun t ht ⟨v, hv⟩ => ?_
    have hre : (g v).re = M+1 := by rw [hv]; simp [ht0]
    have him := hgr v (by rw [hre]; linarith)
    rw [hv] at him
    simp [ha] at him
    linarith
  obtain ⟨hUf, hDf, hdf, hcf, -, hPDf, ⟨Y1, hY1⟩, ⟨Z1, hZ1⟩⟩ := hf.sides
  obtain ⟨hUg, hDg, hdg, hcg, hPUg, -, ⟨Y2, hY2⟩, ⟨Z2, hZ2⟩⟩ := hg.sides
  have hfg : range f ⊆ (range g)ᶜ := fun z hz => disjoint_left.1 hd hz
  have hgf : range g ⊆ (range f)ᶜ := fun z hz => disjoint_right.1 hd hz
  have h1 : range g ⊆ upSet f :=
    (isPreconnected_range hg.cont).subset_left_of_subset_union hUf hDf hdf (hcf ▸ hgf) ⟨g u0, ⟨u0, rfl⟩, hq⟩
  have h2 : range f ⊆ downSet g :=
    (isPreconnected_range hf.cont).subset_right_of_subset_union hUg hDg hdg (hcg ▸ hfg) ⟨f t0, ⟨t0, rfl⟩, hp⟩
  refine ⟨?_, ?_, h2, h1⟩
  · refine hPDf.subset_right_of_subset_union hUg hDg hdg ?_ ?_
    · rw [hcg]
      rintro z hz ⟨u, rfl⟩
      exact Set.disjoint_left.1 hdf (h1 ⟨u, rfl⟩) hz
    · exact ⟨((min Z1 Z2 : ℝ) : ℂ) * Complex.I, hZ1 _ (min_le_left _ _), hZ2 _ (min_le_right _ _)⟩
  · refine hPUg.subset_left_of_subset_union hUf hDf hdf ?_ ?_
    · rw [hcf]
      rintro z hz ⟨t, rfl⟩
      exact Set.disjoint_left.1 hdg hz (h2 ⟨t, rfl⟩)
    · exact ⟨((max Y1 Y2 : ℝ) : ℂ) * Complex.I, hY2 _ (le_max_right _ _), hY1 _ (le_max_left _ _)⟩

theorem Line.right_height {m : ℝ} {f : ℝ → ℂ} {h e : ℝ} (hf : Line m f h e) (hm : 0 < m) :
    ∀ t, m < (f t).re → (f t).im = e := by
  intro t ht
  rcases hf.cases hm t with ⟨h0, a1, -⟩ | ⟨-, -, a2⟩ | ⟨-, a1⟩
  · linarith
  · exact a2
  · linarith [a1.2]

theorem Lt.of_disj {m : ℝ} {f g : ℝ → ℂ} {h e h' e' : ℝ} (hf : Line m f h e) (hg : Line m g h' e')
    (hm : 0 < m) (hd : Disjoint (range f) (range g)) (he : e < e') : Lt f g :=
  (lines_lower hf.proper hg.proper hd m e e' (hf.right_height hm) (hg.right_height hm) he).2.2.1

theorem Lt.disj {f g : ℝ → ℂ} (hg : ProperLine g) (hl : Lt f g) : Disjoint (range f) (range g) := by
  rw [disjoint_left]
  intro z hz hz'
  have h1 := hl hz
  have h2 : z ∈ (range g)ᶜ := hg.sides.2.2.2.1 ▸ Or.inr h1
  exact h2 hz'

/-- What the order gives. -/
theorem Lt.all {m : ℝ} {f g : ℝ → ℂ} {h e h' e' : ℝ} (hf : Line m f h e) (hg : Line m g h' e')
    (hm : 0 < m) (hl : Lt f g) :
    e < e' ∧ downSet f ⊆ downSet g ∧ upSet g ⊆ upSet f ∧ range g ⊆ upSet f := by
  have hd := hl.disj hg.proper
  have hlt : e < e' := by
    rcases lt_trichotomy e e' with h1 | h1 | h1
    · exact h1
    · exfalso
      refine disjoint_left.1 hd ⟨2, rfl⟩ ⟨2, ?_⟩
      rw [hg.right 2 (by norm_num), hf.right 2 (by norm_num), h1]
    · exfalso
      have H := lines_lower hg.proper hf.proper hd.symm m e' e (hg.right_height hm)
        (hf.right_height hm) h1
      exact disjoint_left.1 hg.proper.sides.2.2.1 (H.2.2.2 ⟨0, rfl⟩) (hl ⟨0, rfl⟩)
  have H := lines_lower hf.proper hg.proper hd m e e' (hf.right_height hm) (hg.right_height hm) hlt
  exact ⟨hlt, H.1, H.2.1, H.2.2.2⟩

theorem Lt.of_above {m : ℝ} {f g : ℝ → ℂ} {h e h' e' : ℝ} (hf : Line m f h e) (hg : Line m g h' e')
    (hm : 0 < m) (hs : range g ⊆ upSet f) : Lt f g := by
  have hd : Disjoint (range f) (range g) := by
    rw [disjoint_left]
    intro z hz hz'
    have h2 : z ∈ (range f)ᶜ := hf.proper.sides.2.2.2.1 ▸ Or.inl (hs hz')
    exact h2 hz
  refine Lt.of_disj hf hg hm hd ?_
  rcases lt_trichotomy e e' with h1 | h1 | h1
  · exact h1
  · exfalso
    refine disjoint_left.1 hd ⟨2, rfl⟩ ⟨2, ?_⟩
    rw [hg.right 2 (by norm_num), hf.right 2 (by norm_num), h1]
  · exfalso
    have H := lines_lower hg.proper hf.proper hd.symm m e' e (hg.right_height hm)
      (hf.right_height hm) h1
    exact disjoint_left.1 hf.proper.sides.2.2.1 (hs ⟨0, rfl⟩) (H.2.2.1 ⟨0, rfl⟩)

theorem Lt.trans {m : ℝ} {f g k : ℝ → ℂ} {h' e' h'' e'' : ℝ} (hg : Line m g h' e')
    (hk : Line m k h'' e'') (hm : 0 < m) (h1 : Lt f g) (h2 : Lt g k) : Lt f k :=
  Subset.trans h1 (Lt.all hg hk hm h2).2.1

/-! ## Translation of the sides -/

theorem up_deck {f : ℝ → ℂ} (hf : ProperLine f) (hg : ∀ j, ProperLine (D j f)) (j : ℤ) {z : ℂ}
    (hz : z ∈ upSet f) : deck j z ∈ upSet (D j f) := by
  obtain ⟨-, -, -, hcov, hpc, -, ⟨Y, hY⟩, -⟩ := hf.sides
  obtain ⟨hU, hDn, hdisj, hcov', -, -, ⟨Y', hY'⟩, -⟩ := (hg j).sides
  have hsub : deck j '' upSet f ⊆ upSet (D j f) ∪ downSet (D j f) := by
    rw [hcov']
    rintro _ ⟨w, hw, rfl⟩ ⟨t, ht⟩
    have h1 : f t = w := add_right_cancel (b := fullTurn * j * Complex.I) ht
    have h2 : w ∈ (range f)ᶜ := hcov ▸ Or.inl hw
    exact h2 ⟨t, h1⟩
  refine (hpc.image _ (cont_deck j).continuousOn).subset_left_of_subset_union hU hDn hdisj hsub
    ?_ ⟨z, hz, rfl⟩
  set y := max Y (Y' - fullTurn * j)
  refine ⟨deck j ((y:ℂ) * Complex.I), ⟨_, hY y (le_max_left _ _), rfl⟩, ?_⟩
  have e1 : deck j ((y:ℂ) * Complex.I) = ((y + fullTurn * j : ℝ) : ℂ) * Complex.I := by
    unfold deck; push_cast; ring
  rw [e1]
  exact hY' _ (by have := le_max_right Y (Y' - fullTurn * j); linarith)

theorem down_deck {f : ℝ → ℂ} (hf : ProperLine f) (hg : ∀ j, ProperLine (D j f)) (j : ℤ) {z : ℂ}
    (hz : z ∈ downSet f) : deck j z ∈ downSet (D j f) := by
  obtain ⟨-, -, -, hcov, -, hpc, -, ⟨Y, hY⟩⟩ := hf.sides
  obtain ⟨hU, hDn, hdisj, hcov', -, -, -, ⟨Y', hY'⟩⟩ := (hg j).sides
  have hsub : deck j '' downSet f ⊆ upSet (D j f) ∪ downSet (D j f) := by
    rw [hcov']
    rintro _ ⟨w, hw, rfl⟩ ⟨t, ht⟩
    have h1 : f t = w := add_right_cancel (b := fullTurn * j * Complex.I) ht
    have h2 : w ∈ (range f)ᶜ := hcov ▸ Or.inr hw
    exact h2 ⟨t, h1⟩
  refine (hpc.image _ (cont_deck j).continuousOn).subset_right_of_subset_union hU hDn hdisj hsub
    ?_ ⟨z, hz, rfl⟩
  set y := min Y (Y' - fullTurn * j)
  refine ⟨deck j ((y:ℂ) * Complex.I), ⟨_, hY y (min_le_left _ _), rfl⟩, ?_⟩
  have e1 : deck j ((y:ℂ) * Complex.I) = ((y + fullTurn * j : ℝ) : ℂ) * Complex.I := by
    unfold deck; push_cast; ring
  rw [e1]
  exact hY' _ (by have := min_le_right Y (Y' - fullTurn * j); linarith)

theorem Lt.shift {m : ℝ} {f g : ℝ → ℂ} {h e : ℝ} (hg : Line m g h e) (hl : Lt f g) (j : ℤ) :
    Lt (D j f) (D j g) := by
  rintro _ ⟨t, rfl⟩
  exact down_deck hg.proper (fun k => (hg.translate k).proper) j (hl ⟨t, rfl⟩)

/-- Shifting a relation between two translates. -/
theorem Lt.shift' {m : ℝ} {f g : ℝ → ℂ} {h e : ℝ} (hg : Line m g h e) {i k : ℤ}
    (hl : Lt (D i f) (D k g)) (j i' k' : ℤ) (hi : j + i = i') (hk : j + k = k') :
    Lt (D i' f) (D k' g) := by
  have := Lt.shift (hg.translate k) hl j
  rwa [D_D, D_D, hi, hk] at this

/-- The translates of a line which lies over its predecessor are increasing. -/
theorem Lt.iterate {m : ℝ} {f : ℝ → ℂ} {h e : ℝ} (hf : Line m f h e) (hm : 0 < m)
    (hs : Lt (D (-1) f) f) {i k : ℤ} (hik : i < k) : Lt (D i f) (D k f) := by
  have step : ∀ n : ℤ, Lt (D n f) (D (n+1) f) := by
    intro n
    have h0 : Lt (D (-1) f) (D 0 f) := by rwa [D_zero]
    exact Lt.shift' hf h0 (n+1) n (n+1) (by ring) (by ring)
  have : ∀ n : ℕ, Lt (D i f) (D (i + 1 + n) f) := by
    intro n
    induction n with
    | zero => simpa using step i
    | succ n ih =>
      have e1 : i + 1 + ((n+1 : ℕ) : ℤ) = (i+1+n) + 1 := by push_cast; ring
      rw [e1]
      exact Lt.trans (hf.translate _) (hf.translate _) hm ih (step _)
  have e2 : k = i + 1 + ((k - i - 1).toNat : ℤ) := by
    rw [Int.toNat_of_nonneg (by omega)]; ring
  rw [e2]; exact this _

theorem Lt.iterate_le {m : ℝ} {f : ℝ → ℂ} {h e : ℝ} (hf : Line m f h e) (hm : 0 < m)
    (hs : Lt (D (-1) f) f) {g : ℝ → ℂ} {i k : ℤ} (hik : i ≤ k) (hg : Lt g (D i f)) :
    Lt g (D k f) := by
  rcases eq_or_lt_of_le hik with h1 | h1
  · rwa [← h1]
  · exact Lt.trans (hf.translate _) (hf.translate _) hm hg (Lt.iterate hf hm hs h1)

theorem Lt.le_iterate {m : ℝ} {f : ℝ → ℂ} {h e : ℝ} (hf : Line m f h e) (hm : 0 < m)
    (hs : Lt (D (-1) f) f) {g : ℝ → ℂ} {h' e' : ℝ} (hg : Line m g h' e') {i k : ℤ} (hik : i ≤ k)
    (hl : Lt (D k f) g) : Lt (D i f) g := by
  rcases eq_or_lt_of_le hik with h1 | h1
  · rwa [h1]
  · exact Lt.trans (hf.translate _) hg hm (Lt.iterate hf hm hs h1) hl

/-! ## Lower and upper closed sides -/

def Lc (f : ℝ → ℂ) : Set ℂ := (upSet f)ᶜ
def Uc (f : ℝ → ℂ) : Set ℂ := (downSet f)ᶜ

theorem isClosed_Lc {f : ℝ → ℂ} (hf : ProperLine f) : IsClosed (Lc f) := hf.sides.1.isClosed_compl
theorem isClosed_Uc {f : ℝ → ℂ} (hf : ProperLine f) : IsClosed (Uc f) := hf.sides.2.1.isClosed_compl

theorem disj_Lc_Uc {m : ℝ} {f g : ℝ → ℂ} {h e h' e' : ℝ} (hf : Line m f h e) (hg : Line m g h' e')
    (hm : 0 < m) (hl : Lt f g) : Disjoint (Lc f) (Uc g) := by
  rw [disjoint_left]
  intro z hz hz'
  apply hz'
  by_cases h1 : z ∈ range f
  · exact hl h1
  · have h2 : z ∈ upSet f ∪ downSet f := by rw [hf.proper.sides.2.2.2.1]; exact h1
    exact (Lt.all hf hg hm hl).2.1 (h2.resolve_left hz)

theorem up_of_ray {f : ℝ → ℂ} (hf : ProperLine f) {z : ℂ}
    (h : ∀ t, (f t).re = z.re → (f t).im < z.im) : z ∈ upSet f := by
  refine hf.mem_upSet_of_ray fun s hs ⟨t, ht⟩ => ?_
  have h1 : (f t).re = z.re := by rw [ht]; simp
  have h2 := h t h1
  rw [ht] at h2
  simp at h2
  linarith

theorem down_of_ray {f : ℝ → ℂ} (hf : ProperLine f) {z : ℂ}
    (h : ∀ t, (f t).re = z.re → z.im < (f t).im) : z ∈ downSet f := by
  refine hf.mem_downSet_of_ray fun s hs ⟨t, ht⟩ => ?_
  have h1 : (f t).re = z.re := by rw [ht]; simp
  have h2 := h t h1
  rw [ht] at h2
  simp at h2
  linarith

theorem Line.side_of {m : ℝ} {f : ℝ → ℂ} {h e : ℝ} (hf : Line m f h e) {z : ℂ} {c : ℝ}
    (hz : ∀ t, (f t).re = z.re → (f t).im = c) (hr : z.im = c → z ∈ range f) :
    (z ∈ Lc f ↔ z.im ≤ c) ∧ (z ∈ Uc f ↔ c ≤ z.im) := by
  have hdisj := hf.proper.sides.2.2.1
  have hcov := hf.proper.sides.2.2.2.1
  rcases lt_trichotomy z.im c with h1 | h1 | h1
  · have hd : z ∈ downSet f := down_of_ray hf.proper fun t ht => by rw [hz t ht]; exact h1
    refine ⟨⟨fun _ => h1.le, fun _ hu => disjoint_left.1 hdisj hu hd⟩,
      ⟨fun h2 => (h2 hd).elim, fun h2 => by linarith⟩⟩
  · have h2 := hr h1
    have h3 : z ∉ upSet f ∪ downSet f := by rw [hcov]; exact fun h4 => h4 h2
    exact ⟨⟨fun _ => h1.le, fun _ hu => h3 (Or.inl hu)⟩, ⟨fun _ => h1.ge, fun _ hd => h3 (Or.inr hd)⟩⟩
  · have hu : z ∈ upSet f := up_of_ray hf.proper fun t ht => by rw [hz t ht]; exact h1
    refine ⟨⟨fun h2 => (h2 hu).elim, fun h2 => by linarith⟩,
      ⟨fun _ => h1.le, fun _ hd => disjoint_left.1 hdisj hu hd⟩⟩

theorem Line.side_left {m : ℝ} {f : ℝ → ℂ} {h e : ℝ} (hf : Line m f h e) (hm : 0 < m) {z : ℂ}
    (hz : z.re ≤ 0) : (z ∈ Lc f ↔ z.im ≤ h) ∧ (z ∈ Uc f ↔ h ≤ z.im) := by
  refine hf.side_of (fun t ht => ?_) (fun h1 => ⟨z.re, ?_⟩)
  · rcases hf.cases hm t with ⟨-, -, a2⟩ | ⟨h1, a1, a2⟩ | ⟨-, a1⟩
    · exact a2
    · linarith
    · linarith [a1.1]
  · rw [hf.left _ hz]
    apply Complex.ext <;> simp [h1]

theorem Line.side_right {m : ℝ} {f : ℝ → ℂ} {h e : ℝ} (hf : Line m f h e) (hm : 0 < m) {z : ℂ}
    (hz : m ≤ z.re) : (z ∈ Lc f ↔ z.im ≤ e) ∧ (z ∈ Uc f ↔ e ≤ z.im) := by
  refine hf.side_of (fun t ht => ?_) (fun h1 => ⟨1 + (z.re - m), ?_⟩)
  · rcases hf.cases hm t with ⟨h0, a1, -⟩ | ⟨-, -, a2⟩ | ⟨-, a1⟩
    · linarith
    · exact a2
    · linarith [a1.2]
  · rw [hf.right _ (by linarith)]
    apply Complex.ext <;> simp [h1]

theorem Line.bdd {m : ℝ} {f : ℝ → ℂ} {h e : ℝ} (hf : Line m f h e) (hm : 0 < m) :
    ∃ B : ℝ, ∀ t, |(f t).im| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1)
    (Complex.continuous_im.comp hf.proper.cont).continuousOn
  refine ⟨max (max |h| |e|) B, fun t => ?_⟩
  rcases hf.cases hm t with ⟨-, -, a2⟩ | ⟨-, -, a2⟩ | ⟨a1, -⟩
  · rw [a2]; exact le_max_of_le_left (le_max_left _ _)
  · rw [a2]; exact le_max_of_le_left (le_max_right _ _)
  · exact le_max_of_le_right (hB t ⟨a1.1.le, a1.2.le⟩)

theorem Line.bdd_sides {m : ℝ} {f : ℝ → ℂ} {h e : ℝ} (hf : Line m f h e) (hm : 0 < m) :
    ∃ B : ℝ, (∀ z ∈ Lc f, z.im ≤ B) ∧ (∀ z ∈ Uc f, -B ≤ z.im) := by
  obtain ⟨B, hB⟩ := hf.bdd hm
  refine ⟨B, fun z hz => ?_, fun z hz => ?_⟩
  · by_contra hc
    exact hz (up_of_ray hf.proper fun t _ => lt_of_le_of_lt ((abs_le.1 (hB t)).2) (not_le.1 hc))
  · by_contra hc
    exact hz (down_of_ray hf.proper fun t _ => lt_of_lt_of_le (not_le.1 hc) ((abs_le.1 (hB t)).1))

/-- Near the left edge the lower side of a line stays near its starting height. -/
theorem Line.near {m : ℝ} {f : ℝ → ℂ} {h e : ℝ} (hf : Line m f h e) (hm : 0 < m) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ Lc f, z.re ≤ ε → z.im ≤ h + 1/2 := by
  set K := Icc (0:ℝ) 1 ∩ {t | (1/2:ℝ) ≤ |(f t).im - h|}
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_le continuous_const
    (continuous_abs.comp ((Complex.continuous_im.comp hf.proper.cont).sub continuous_const)))
  have hpos : ∀ t ∈ K, 0 < (f t).re := by
    rintro t ⟨ht, h1⟩
    change (1/2:ℝ) ≤ |(f t).im - h| at h1
    rcases hf.cases hm t with ⟨-, -, a2⟩ | ⟨ht1, a1, -⟩ | ⟨-, a1⟩
    · rw [a2] at h1; norm_num at h1
    · linarith
    · exact a1.1
  have : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ K, ε < (f t).re := by
    rcases K.eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, fun t ht => by rw [h0] at ht; exact ht.elim⟩
    · obtain ⟨t0, ht0, hmin⟩ := hK.exists_isMinOn h0
        (Complex.continuous_re.comp hf.proper.cont).continuousOn
      refine ⟨(f t0).re/2, half_pos (hpos t0 ht0), fun t ht => ?_⟩
      have h1 : (f t0).re ≤ (f t).re := hmin ht
      linarith [hpos t0 ht0]
  obtain ⟨ε, hε, hK'⟩ := this
  refine ⟨min ε (m/2), lt_min hε (half_pos hm), fun z hz hre => ?_⟩
  by_contra hc
  refine hz (up_of_ray hf.proper fun t ht => ?_)
  have h1 : (f t).re ≤ min ε (m/2) := ht ▸ hre
  have hz' := not_le.1 hc
  rcases hf.cases hm t with ⟨-, -, a2⟩ | ⟨ht1, a1, -⟩ | ⟨a0, -⟩
  · rw [a2]; linarith
  · have := min_le_right ε (m/2); linarith
  · by_contra h2
    have h3 : t ∈ K := by
      refine ⟨⟨a0.1.le, a0.2.le⟩, ?_⟩
      change (1/2:ℝ) ≤ |(f t).im - h|
      refine le_trans ?_ (le_abs_self _)
      linarith [not_lt.1 h2]
    have := hK' t h3
    have := min_le_left ε (m/2)
    linarith

/-- Near the right edge a line stays near its final height. -/
theorem Line.near_right {m : ℝ} {f : ℝ → ℂ} {h e : ℝ} (hf : Line m f h e) (hm : 0 < m) :
    ∃ δ : ℝ, 0 < δ ∧ δ < m/2 ∧ ∀ z : ℂ, m - δ ≤ z.re →
      (z ∈ Lc f → z.im ≤ e + 1/2) ∧ (z ∈ Uc f → e - 1/2 ≤ z.im) := by
  set K := Icc (0:ℝ) 1 ∩ {t | (1/2:ℝ) ≤ |(f t).im - e|}
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_le continuous_const
    (continuous_abs.comp ((Complex.continuous_im.comp hf.proper.cont).sub continuous_const)))
  have hlt : ∀ t ∈ K, (f t).re < m := by
    rintro t ⟨ht, h1⟩
    change (1/2:ℝ) ≤ |(f t).im - e| at h1
    rcases hf.cases hm t with ⟨h0, a1, -⟩ | ⟨-, -, a2⟩ | ⟨-, a1⟩
    · linarith
    · rw [a2] at h1; norm_num at h1
    · exact a1.2
  have : ∃ δ : ℝ, 0 < δ ∧ δ < m/2 ∧ ∀ t ∈ K, (f t).re < m - δ := by
    rcases K.eq_empty_or_nonempty with h0 | h0
    · exact ⟨m/4, by linarith, by linarith, fun t ht => by rw [h0] at ht; exact ht.elim⟩
    · obtain ⟨t0, ht0, hmax⟩ := hK.exists_isMaxOn h0
        (Complex.continuous_re.comp hf.proper.cont).continuousOn
      have h1 := hlt t0 ht0
      refine ⟨min ((m - (f t0).re)/2) (m/4), lt_min (by linarith) (by linarith),
        lt_of_le_of_lt (min_le_right _ _) (by linarith), fun t ht => ?_⟩
      have h2 : (f t).re ≤ (f t0).re := hmax ht
      have := min_le_left ((m - (f t0).re)/2) (m/4)
      linarith
  obtain ⟨δ, hδ, hδm, hK'⟩ := this
  have key : ∀ (z : ℂ), m - δ ≤ z.re → ∀ t, (f t).re = z.re →
      (f t).im = e ∨ |(f t).im - e| < 1/2 := by
    intro z hz t ht
    rcases hf.cases hm t with ⟨h0, a1, -⟩ | ⟨-, -, a2⟩ | ⟨a0, -⟩
    · linarith
    · exact Or.inl a2
    · refine Or.inr (not_le.1 fun h1 => ?_)
      have := hK' t ⟨⟨a0.1.le, a0.2.le⟩, h1⟩
      linarith
  refine ⟨δ, hδ, hδm, fun z hz => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
  · by_contra hc
    refine h1 (up_of_ray hf.proper fun t ht => ?_)
    have h2 := not_le.1 hc
    rcases key z hz t ht with h3 | h3
    · rw [h3]; linarith
    · have := (abs_lt.1 h3).2; linarith
  · by_contra hc
    refine h1 (down_of_ray hf.proper fun t ht => ?_)
    have h2 := not_le.1 hc
    rcases key z hz t ht with h3 | h3
    · rw [h3]; linarith
    · have := (abs_lt.1 h3).1; linarith

/-! ## Arcs -/

def Arc (m : ℝ) (h : ℝ) (c : Curve) (e : ℝ) : Prop :=
  c.Simple ∧ c.start = pt ((h:ℂ) * Complex.I) ∧ c.finish = pt ((m:ℂ) + (e:ℂ) * Complex.I) ∧
    c.openTrace ⊆ strip m

def L (m : ℝ) (c : Curve) : ℝ → ℂ := (xline m c).pos

theorem run_cont (c : Curve) : Continuous c.run := by
  have : c.run = Set.IccExtend zero_le_one c.rep := by
    funext t
    unfold Curve.run
    split_ifs with h h'
    · rw [Set.IccExtend_of_mem _ _ h]
    · rw [Set.IccExtend_of_le_left _ _ h'.le]; rfl
    · have : 1 ≤ t := by
        by_contra h1; exact h ⟨not_lt.1 h', (not_le.1 h1).le⟩
      rw [Set.IccExtend_of_right_le _ _ this]; rfl
  rw [this]
  exact c.rep.continuous.comp continuous_projIcc

theorem run_low (c : Curve) {t : ℝ} (ht : t ≤ 0) : c.run t = c.start := by
  unfold Curve.start Curve.run
  rcases eq_or_lt_of_le ht with h | h
  · rw [h]
  · have h1 : t ∉ unitInterval := fun h2 => by linarith [h2.1]
    have h2 : (0:ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
    rw [dif_neg h1, dif_pos h2, if_pos h]
    rfl

theorem run_high (c : Curve) {t : ℝ} (ht : 1 ≤ t) : c.run t = c.finish := by
  unfold Curve.finish Curve.run
  rcases eq_or_lt_of_le ht with h | h
  · rw [← h]
  · have h1 : t ∉ unitInterval := fun h2 => by linarith [h2.2]
    have h2 : (1:ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
    rw [dif_neg h1, dif_pos h2, if_neg (by linarith)]
    rfl

theorem Arc.fin {m h e : ℝ} {c : Curve} (hc : Arc m h c e) (t : ℝ) :
    c.run t = pt (value (c.run t)) := by
  have : ∃ z, c.run t = pt z := by
    rcases le_or_gt t 0 with h0 | h0
    · exact ⟨_, (run_low c h0).trans hc.2.1⟩
    rcases le_or_gt 1 t with h1 | h1
    · exact ⟨_, (run_high c h1).trans hc.2.2.1⟩
    · obtain ⟨z, -, hz⟩ := hc.2.2.2 ⟨t, ⟨h0, h1⟩, rfl⟩
      exact ⟨z, hz.symm⟩
  obtain ⟨z, hz⟩ := this
  rw [hz]; rfl

theorem Arc.L_eq {m h e : ℝ} {c : Curve} (hc : Arc m h c e) (t : ℝ) :
    L m c t = value (c.run t) + ((min t 0 : ℝ) : ℂ) + ((max (t-1) 0 : ℝ) : ℂ) := by
  change (if t < 0 then value c.start+(t:ℂ) else if t ≤ 1 then value (c.run t)
    else value c.finish+((t-1 : ℝ) : ℂ)) = _
  split_ifs with h0 h1
  · rw [run_low c h0.le, min_eq_left h0.le, max_eq_right (by linarith)]; simp
  · rw [min_eq_right (not_lt.1 h0), max_eq_right (by linarith)]; simp
  · have h2 := not_le.1 h1
    rw [run_high c h2.le, min_eq_right (not_lt.1 h0), max_eq_left (by linarith)]; simp

theorem Arc.line {m h e : ℝ} {c : Curve} (hc : Arc m h c e) (hm : 0 < m) : Line m (L m c) h e := by
  have hleft : ∀ t : ℝ, t ≤ 0 → L m c t = (h:ℂ) * Complex.I + (t:ℂ) := by
    intro t ht
    rw [hc.L_eq, run_low c ht, hc.2.1, min_eq_left ht, max_eq_right (by linarith)]
    simp [value, pt]
  have hright : ∀ t : ℝ, 1 ≤ t → L m c t = (m:ℂ) + (e:ℂ) * Complex.I + ((t-1 : ℝ) : ℂ) := by
    intro t ht
    rw [hc.L_eq, run_high c ht, hc.2.2.1, min_eq_right (by linarith), max_eq_left (by linarith)]
    simp [value, pt]
  have hmidv : ∀ t ∈ Ioo (0:ℝ) 1, L m c t = value (c.run t) := by
    intro t ht
    rw [hc.L_eq, min_eq_right ht.1.le, max_eq_right (by linarith [ht.2])]
    simp
  have hmid : ∀ t ∈ Ioo (0:ℝ) 1, (L m c t).re ∈ Ioo 0 m := by
    intro t ht
    rw [hmidv t ht]
    obtain ⟨z, hz, he⟩ := hc.2.2.2 ⟨t, ht, rfl⟩
    rw [← he]
    exact hz
  have hcont : Continuous (L m c) := by
    have h1 : Continuous fun t => value (c.run t) := by
      refine continuous_iff_continuousAt.2 fun t => ?_
      have h2 : ContinuousAt value (c.run t) := by
        rw [hc.fin t]
        refine (OnePoint.isOpenEmbedding_coe.continuousAt_iff).1 ?_
        exact continuousAt_id
      exact h2.comp (run_cont c).continuousAt
    have h3 : L m c = fun t => value (c.run t) + ((min t 0 : ℝ) : ℂ) + ((max (t-1) 0 : ℝ) : ℂ) :=
      funext hc.L_eq
    rw [h3]
    exact (h1.add (Complex.continuous_ofReal.comp (continuous_id.min continuous_const))).add
      (Complex.continuous_ofReal.comp ((continuous_id.sub continuous_const).max continuous_const))
  have hcases : ∀ t : ℝ, (t ≤ 0 ∧ (L m c t).re = t) ∨ (1 ≤ t ∧ (L m c t).re = m + (t-1)) ∨
      (t ∈ Ioo (0:ℝ) 1 ∧ (L m c t).re ∈ Ioo 0 m) := by
    intro t
    rcases le_or_gt t 0 with h0 | h0
    · refine Or.inl ⟨h0, ?_⟩; rw [hleft t h0]; simp
    rcases le_or_gt 1 t with h1 | h1
    · refine Or.inr (Or.inl ⟨h1, ?_⟩); rw [hright t h1]; simp
    · exact Or.inr (Or.inr ⟨⟨h0, h1⟩, hmid t ⟨h0, h1⟩⟩)
  refine ⟨⟨hcont, ?_, ?_, ?_⟩, hleft, hright, hmid⟩
  · intro x y hxy
    have hre := congrArg Complex.re hxy
    rcases hcases x with ⟨hx, a1⟩ | ⟨hx, a1⟩ | ⟨hx, a1⟩ <;>
      rcases hcases y with ⟨hy, b1⟩ | ⟨hy, b1⟩ | ⟨hy, b1⟩
    · linarith
    · linarith
    · linarith [b1.1]
    · linarith
    · linarith
    · linarith [b1.2]
    · linarith [a1.1]
    · linarith [a1.2]
    · rw [hmidv x hx, hmidv y hy] at hxy
      refine hc.1 ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ ?_
      rw [hc.fin x, hc.fin y, hxy]
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_le_atBot (0:ℝ)] with t ht
    change t = (L m c t).re
    rw [hleft t ht]; simp
  · have h1 : Tendsto (fun t : ℝ => t + (m-1)) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    change t + (m-1) = (L m c t).re
    rw [hright t ht]; simp; ring

/-- The open trace of an arc is the middle part of its line. -/
theorem Arc.mem_open {m h e : ℝ} {c : Curve} (hc : Arc m h c e) (x : Sph) :
    x ∈ c.openTrace ↔ ∃ z ∈ L m c '' Ioo 0 1, x = pt z := by
  have hmidv : ∀ t ∈ Ioo (0:ℝ) 1, pt (L m c t) = c.run t := by
    intro t ht
    rw [hc.L_eq, min_eq_right ht.1.le, max_eq_right (by linarith [ht.2])]
    simp only [Complex.ofReal_zero, add_zero]
    exact (hc.fin t).symm
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, ⟨t, ht, rfl⟩, (hmidv t ht).symm⟩
  · rintro ⟨z, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, (hmidv t ht).symm⟩

/-! ## The planar lemma -/

/-- The words of the planar lemma (tasks/77.4/ArcBetween.lean). -/
abbrev Planar : Prop :=
  ∀ (m : ℝ), 0 < m → ∀ (F G : Set ℂ), IsClosed F → IsClosed G → Disjoint F G →
  ∀ a0 a1 c0 c1 : ℝ,
    (∀ z : ℂ, z.re ≤ 0 → (z ∈ F ↔ z.im ≤ a0)) → (∀ z : ℂ, m ≤ z.re → (z ∈ F ↔ z.im ≤ a1)) →
    (∀ z : ℂ, z.re ≤ 0 → (z ∈ G ↔ c0 ≤ z.im)) → (∀ z : ℂ, m ≤ z.re → (z ∈ G ↔ c1 ≤ z.im)) →
  ∀ y0 ∈ Ioo a0 c0, ∀ y1 ∈ Ioo a1 c1,
    JoinedIn Fᶜ (((-1 : ℝ) : ℂ) + (y0 : ℂ) * Complex.I) (((m + 1 : ℝ) : ℂ) + (y1 : ℂ) * Complex.I) →
    JoinedIn Gᶜ (((-1 : ℝ) : ℂ) + (y0 : ℂ) * Complex.I) (((m + 1 : ℝ) : ℂ) + (y1 : ℂ) * Complex.I) →
    ∃ s : Curve, s.Simple ∧ s.start = pt ((y0 : ℂ) * Complex.I) ∧
      s.finish = pt ((m : ℂ) + (y1 : ℂ) * Complex.I) ∧
      s.openTrace ⊆ pt '' {z : ℂ | z.re ∈ Ioo 0 m} ∧ ∀ z : ℂ, pt z ∈ s.trace → z ∉ F ∪ G

/-- Two points over the set (in the direction `σ`) are joined by going far up or down. -/
theorem joined_far (S : Set ℂ) (σ x0 x1 y0 y1 Y : ℝ) (h0 : ∀ y, σ * y0 ≤ σ * y → (x0:ℂ) + (y:ℂ) * Complex.I ∉ S)
    (h1 : ∀ y, σ * y1 ≤ σ * y → (x1:ℂ) + (y:ℂ) * Complex.I ∉ S)
    (hY : ∀ z : ℂ, z.im = Y → z ∉ S) (hY0 : σ * y0 ≤ σ * Y) (hY1 : σ * y1 ≤ σ * Y) :
    JoinedIn Sᶜ ((x0:ℂ) + (y0:ℂ) * Complex.I) ((x1:ℂ) + (y1:ℂ) * Complex.I) := by
  have vert : ∀ x y : ℝ, (∀ t, σ * y ≤ σ * t → (x:ℂ) + (t:ℂ) * Complex.I ∉ S) → σ * y ≤ σ * Y →
      JoinedIn Sᶜ ((x:ℂ) + (y:ℂ) * Complex.I) ((x:ℂ) + (Y:ℂ) * Complex.I) := by
    intro x y h hy
    refine JoinedIn.of_segment_subset ?_
    rintro w ⟨p, q, hp, hq, hpq, rfl⟩
    have e1 : p • ((x:ℂ) + (y:ℂ) * Complex.I) + q • ((x:ℂ) + (Y:ℂ) * Complex.I)
        = (x:ℂ) + ((p*y + q*Y : ℝ) : ℂ) * Complex.I := by
      have : (p:ℂ) + (q:ℂ) = 1 := by exact_mod_cast hpq
      simp only [Complex.real_smul]
      push_cast
      linear_combination (x:ℂ) * this
    rw [e1]
    refine h _ ?_
    have e2 : σ * (p*y + q*Y) = σ*y + q * (σ*Y - σ*y) := by
      have : p = 1 - q := by linarith
      rw [this]; ring
    rw [e2]
    have := mul_nonneg hq (sub_nonneg.2 hy)
    linarith
  have hor : JoinedIn Sᶜ ((x0:ℂ) + (Y:ℂ) * Complex.I) ((x1:ℂ) + (Y:ℂ) * Complex.I) := by
    refine JoinedIn.of_segment_subset ?_
    rintro w ⟨p, q, -, -, hpq, rfl⟩
    refine hY _ ?_
    simp only [Complex.real_smul, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, zero_add]
    have : p = 1 - q := by linarith
    simp [this]; ring
  exact ((vert x0 y0 h0 hY0).trans hor).trans (vert x1 y1 h1 hY1).symm

theorem arc_between (hP : Planar) {m : ℝ} (hm : 0 < m) {F G : Set ℂ} (hF : IsClosed F)
    (hG : IsClosed G) (hFG : Disjoint F G) {a0 a1 c0 c1 : ℝ}
    (hF0 : ∀ z : ℂ, z.re ≤ 0 → (z ∈ F ↔ z.im ≤ a0)) (hF1 : ∀ z : ℂ, m ≤ z.re → (z ∈ F ↔ z.im ≤ a1))
    (hG0 : ∀ z : ℂ, z.re ≤ 0 → (z ∈ G ↔ c0 ≤ z.im)) (hG1 : ∀ z : ℂ, m ≤ z.re → (z ∈ G ↔ c1 ≤ z.im))
    (hFb : ∃ B : ℝ, ∀ z ∈ F, z.im ≤ B) (hGb : ∃ B : ℝ, ∀ z ∈ G, B ≤ z.im)
    {y0 y1 : ℝ} (hy0 : y0 ∈ Ioo a0 c0) (hy1 : y1 ∈ Ioo a1 c1) :
    ∃ s : Curve, Arc m y0 s y1 ∧ ∀ z ∈ range (L m s), z ∉ F ∧ z ∉ G := by
  obtain ⟨B, hB⟩ := hFb
  obtain ⟨B', hB'⟩ := hGb
  have re0 : ∀ x y : ℝ, ((x:ℂ) + (y:ℂ) * Complex.I).re = x := by intro x y; simp
  have im0 : ∀ x y : ℝ, ((x:ℂ) + (y:ℂ) * Complex.I).im = y := by intro x y; simp
  have JF : JoinedIn Fᶜ (((-1 : ℝ) : ℂ) + (y0 : ℂ) * Complex.I)
      (((m + 1 : ℝ) : ℂ) + (y1 : ℂ) * Complex.I) := by
    set Y := max (B+1) (max y0 y1)
    refine joined_far F 1 _ _ _ _ Y (fun y hy h => ?_) (fun y hy h => ?_) (fun z hz h => ?_) ?_ ?_
    · have := (hF0 _ (by rw [re0]; norm_num)).1 h
      rw [im0] at this; linarith [hy0.1]
    · have := (hF1 _ (by rw [re0]; linarith)).1 h
      rw [im0] at this; linarith [hy1.1]
    · have := hB z h
      have := le_max_left (B+1) (max y0 y1); linarith
    · rw [one_mul, one_mul]; exact le_trans (le_max_left _ _) (le_max_right _ _)
    · rw [one_mul, one_mul]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have JG : JoinedIn Gᶜ (((-1 : ℝ) : ℂ) + (y0 : ℂ) * Complex.I)
      (((m + 1 : ℝ) : ℂ) + (y1 : ℂ) * Complex.I) := by
    set Y := min (B'-1) (min y0 y1)
    refine joined_far G (-1) _ _ _ _ Y (fun y hy h => ?_) (fun y hy h => ?_) (fun z hz h => ?_) ?_ ?_
    · have := (hG0 _ (by rw [re0]; norm_num)).1 h
      rw [im0] at this; linarith [hy0.2]
    · have := (hG1 _ (by rw [re0]; linarith)).1 h
      rw [im0] at this; linarith [hy1.2]
    · have := hB' z h
      have := min_le_left (B'-1) (min y0 y1); linarith
    · have : Y ≤ y0 := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
    · have : Y ≤ y1 := le_trans (min_le_right _ _) (min_le_right _ _)
      linarith
  obtain ⟨s, h1, h2, h3, h4, h5⟩ :=
    hP m hm F G hF hG hFG a0 a1 c0 c1 hF0 hF1 hG0 hG1 y0 hy0 y1 hy1 JF JG
  have hs : Arc m y0 s y1 := ⟨h1, h2, h3, h4⟩
  refine ⟨s, hs, ?_⟩
  rintro z ⟨t, rfl⟩
  have hl := hs.line hm
  rcases hl.cases hm t with ⟨ht, a1', a2'⟩ | ⟨ht, a1', a2'⟩ | ⟨ht, -⟩
  · have hre : (L m s t).re ≤ 0 := by rw [a1']; exact ht
    exact ⟨fun h => by have := (hF0 _ hre).1 h; linarith [hy0.1, a2'],
      fun h => by have := (hG0 _ hre).1 h; linarith [hy0.2, a2']⟩
  · have hre : m ≤ (L m s t).re := by rw [a1']; linarith
    exact ⟨fun h => by have := (hF1 _ hre).1 h; linarith [hy1.1, a2'],
      fun h => by have := (hG1 _ hre).1 h; linarith [hy1.2, a2']⟩
  · have h6 : pt (L m s t) ∈ s.trace := by
      have h7 : pt (L m s t) ∈ s.openTrace := (hs.mem_open _).2 ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      obtain ⟨u, hu, he⟩ := h7
      exact ⟨u, ⟨hu.1.le, hu.2.le⟩, he⟩
    have h8 := h5 _ h6
    exact ⟨fun h => h8 (Or.inl h), fun h => h8 (Or.inr h)⟩

/-! ## From lines to a good pair and back -/

theorem ofFun_congr {f g : ℝ → Sph} (h : EqOn f g unitInterval) : Curve.ofFun f = Curve.ofFun g := by
  unfold Curve.ofFun
  have : (fun p : RawCurve => ∀ u : unitInterval, p u = f u)
      = fun p : RawCurve => ∀ u : unitInterval, p u = g u := by
    funext p
    exact propext (forall_congr' fun u => by rw [h u.2])
  rw [this]

theorem not_shared (a b : Passage) (ha : Continuous a.pos) (hb : Continuous b.pos)
    (hd : Disjoint (range a.pos) (range b.pos)) : ¬ a.sharedAny b := by
  rintro ⟨s, _, u, _, t, _, v, _, _, _, he⟩
  have key : ∀ c : Passage, Continuous c.pos → ∀ x y, (c.piece x y).start = pt (c.pos x) := by
    intro c hc x y
    unfold Passage.piece
    rw [IGBlueprint.Lib.N4_3Rep.start_ofFun]
    · simp
    · exact (OnePoint.continuous_coe.comp
        (hc.comp (continuous_const.add (continuous_const.mul continuous_id)))).continuousOn
  have h := congrArg Curve.start he
  rw [key a ha, key b hb] at h
  exact disjoint_left.1 hd ⟨s, rfl⟩ ⟨t, (OnePoint.coe_injective h).symm⟩

theorem shared_of_right (a b : Passage) (h : ∀ t : ℝ, 1 ≤ t → a.pos t = b.pos t) (ha : a.I = univ)
    (hb : b.I = univ) : a.sharedAny b := by
  refine ⟨1, by rw [ha]; trivial, 2, by rw [ha]; trivial, 1, by rw [hb]; trivial, 2,
    by rw [hb]; trivial, by norm_num, by norm_num, ?_⟩
  unfold Passage.piece
  refine ofFun_congr fun u hu => ?_
  change pt _ = pt _
  rw [h _ (by have := hu.1; linarith)]

/-- A good pair from the order of its lines. -/
theorem good_of_lines {m a b : ℝ} (hm : 0 < m) {E : Bool → Set Sph} {P R : Curve} {d e : ℝ}
    (hP : Arc m a P d) (hR : Arc m b R e) (hPE : P.finish ∈ E false) (hRE : R.finish ∈ E true)
    (h1 : Lt (D (-1) (L m R)) (L m P)) (h2 : Lt (L m P) (L m R)) : Good m a b E (P, R) := by
  have lP := hP.line hm
  have lR := hR.line hm
  have hself : Lt (D (-1) (L m R)) (L m R) := Lt.trans lP lR hm h1 h2
  have arcfacts : ∀ (h f : ℝ) (B : Curve), Arc m h B f →
      B.finish ∈ oneEdge m ∧ B.trace ⊆ closure (strip m) ∧ B.firstTime (oneEdge m) = 1 ∧
        ∀ z : ℂ, z.re = 0 → pt z ∉ B.openTrace := by
    intro h f B hB
    have hfin : B.finish ∈ oneEdge m := by
      rw [hB.2.2.1]; exact ⟨_, by simp, rfl⟩
    have htr : B.trace ⊆ closure (strip m) := by
      have h1 : B.run '' closure (Ioo (0:ℝ) 1) ⊆ closure (B.run '' Ioo (0:ℝ) 1) :=
        image_closure_subset_closure_image (run_cont B)
      rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] at h1
      exact h1.trans (closure_mono hB.2.2.2)
    have hno : ∀ z : ℂ, z.re = 0 → pt z ∉ B.openTrace := by
      intro z hz hc
      obtain ⟨w, hw, he⟩ := hB.2.2.2 hc
      have : w = z := OnePoint.coe_injective he
      rw [this] at hw
      exact absurd hz (ne_of_gt hw.1)
    refine ⟨hfin, htr, ?_, hno⟩
    refine le_antisymm (csInf_le ⟨0, ?_⟩ (mem_insert _ _))
      (le_csInf ⟨1, mem_insert _ _⟩ ?_)
    · rintro x (rfl | hx)
      · exact zero_le_one
      · exact hx.1.1
    · rintro x (rfl | ⟨hx, hx'⟩)
      · exact le_rfl
      by_contra hc
      have hlt : x < 1 := not_le.1 hc
      obtain ⟨w, hw, he⟩ := hx'
      rcases eq_or_lt_of_le hx.1 with h0 | h0
      · have h3 : B.run x = pt ((h:ℂ) * Complex.I) := by rw [← h0]; exact hB.2.1
        rw [h3] at he
        have : w = (h:ℂ) * Complex.I := OnePoint.coe_injective he
        rw [this] at hw
        change ((h:ℂ) * Complex.I).re = m at hw
        simp at hw
        linarith
      · obtain ⟨w', hw', he'⟩ := hB.2.2.2 ⟨x, ⟨h0, hlt⟩, rfl⟩
        have : w' = w := OnePoint.coe_injective (he'.trans he.symm)
        rw [this] at hw'
        exact absurd hw (ne_of_lt hw'.2)
  have FP := arcfacts _ _ P hP
  have FR := arcfacts _ _ R hR
  refine ⟨⟨⟨?_, ?_, ?_⟩, hPE, hRE⟩, hP.2.2.2, hR.2.2.2, ?_⟩
  · intro s
    cases s
    · refine ⟨hP.1, hP.2.1, FP.1, FP.2.1, FP.2.2.1, fun j e' => FP.2.2.2 _ ?_⟩
      rw [deck_re]; cases e' <;> simp [start, value, pt]
    · refine ⟨hR.1, hR.2.1, FR.1, FR.2.1, FR.2.2.1, fun j e' => FR.2.2.2 _ ?_⟩
      rw [deck_re]; cases e' <;> simp [start, value, pt]
  · change Disjoint (P.trace \ {P.start}) _
    rw [disjoint_left]
    rintro x ⟨⟨t, ht, rfl⟩, hns⟩ ⟨_, ⟨y, -, rfl⟩, he⟩
    have hre : ((y:ℂ) * Complex.I).re = 0 := by simp
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · exact hns (by rw [← h0]; rfl)
    rcases eq_or_lt_of_le ht.2 with h3 | h3
    · have h4 : P.run t = pt ((m:ℂ) + (d:ℂ) * Complex.I) := by rw [h3]; exact hP.2.2.1
      rw [h4] at he
      have := congrArg Complex.re (OnePoint.coe_injective he)
      simp at this
      linarith
    · exact FP.2.2.2 _ hre (he ▸ ⟨t, ⟨h0, h3⟩, rfl⟩)
  · intro j
    change low (tr (xline m P) j) (tr (xline m R) j) ∧
      low (tr (xline m R) j) (tr (xline m P) (j+1)) ∧
      ¬ (tr (xline m P) j).sharedAny (tr (xline m R) j) ∧
      ¬ (tr (xline m R) j).sharedAny (tr (xline m P) (j+1))
    have lowAll : ∀ (p q : Passage) (hp hq hp' hq' : ℝ), Line m p.pos hp hp' → Line m q.pos hq hq' →
        Lt p.pos q.pos → low p q ∧ ¬ p.sharedAny q := by
      intro p q _ _ _ _ lp lq hl
      have H := Lt.all lp lq hm hl
      refine ⟨⟨H.2.1, H.2.2.1, Subset.trans hl subset_closure, Subset.trans H.2.2.2 subset_closure⟩, ?_⟩
      exact not_shared p q lp.proper.cont lq.proper.cont (hl.disj lq.proper)
    have A1 := lowAll (tr (xline m P) j) (tr (xline m R) j) _ _ _ _
      (lP.translate j) (lR.translate j) (Lt.shift lR h2 j)
    have A2 := lowAll (tr (xline m R) j) (tr (xline m P) (j+1)) _ _ _ _
      (lR.translate j) (lP.translate (j+1)) (by
        have h0 : Lt (D (-1) (L m R)) (D 0 (L m P)) := by rwa [D_zero]
        exact Lt.shift' lP h0 (j+1) j (j+1) (by ring) (by ring))
    exact ⟨A1.1, A2.1, A1.2, A2.2⟩
  · intro j
    rw [disjoint_left]
    rintro x hx ⟨y, hy, he⟩
    obtain ⟨z, hz, rfl⟩ := (hP.mem_open x).1 hx
    obtain ⟨w, hw, rfl⟩ := (hR.mem_open y).1 hy
    have hzw : deck j w = z := OnePoint.coe_injective he
    have hz' : z ∈ range (L m P) := image_subset_range _ _ hz
    have hz'' : z ∈ range (D j (L m R)) := by
      obtain ⟨t, -, rfl⟩ := hw
      exact ⟨t, hzw⟩
    rcases lt_or_ge j 0 with hj | hj
    · have h3 : Lt (D j (L m R)) (L m P) :=
        Lt.le_iterate lR hm hself lP (show j ≤ -1 by omega) h1
      exact disjoint_left.1 (h3.disj lP.proper) hz'' hz'
    · have h3 : Lt (L m P) (D j (L m R)) := by
        refine Lt.iterate_le lR hm hself hj ?_
        rwa [D_zero]
      exact disjoint_left.1 (h3.disj (lR.translate j).proper) hz' hz''

/-- The heights and the order of the lines of a good pair. -/
theorem lines_of_good {m a b : ℝ} (hm : 0 < m) (hab : b - a ∈ Ioo 0 fullTurn) {E : Bool → Set Sph}
    (hE : ∀ s, E s ⊆ oneEdge m) {A : Curve × Curve} (hA : Good m a b E A) :
    ∃ d e : ℝ, Arc m a A.1 d ∧ Arc m b A.2 e ∧ Lt (D (-1) (L m A.2)) (L m A.1) ∧
      Lt (L m A.1) (L m A.2) := by
  obtain ⟨⟨⟨hO, -, hC⟩, hPE, hRE⟩, hPo, hRo, hdis⟩ := hA
  have hfin : ∀ (s : Bool) (B : Curve), B.finish ∈ E s →
      ∃ e : ℝ, B.finish = pt ((m:ℂ) + (e:ℂ) * Complex.I) := by
    intro s B hB
    obtain ⟨z, hz, he⟩ := hE s hB
    refine ⟨z.im, he.symm.trans (congrArg pt ?_)⟩
    apply Complex.ext <;> simp [show z.re = m from hz]
  obtain ⟨d, hd⟩ := hfin false A.1 hPE
  obtain ⟨e, he⟩ := hfin true A.2 hRE
  have hP : Arc m a A.1 d := ⟨(hO false).1, (hO false).2.1, hd, hPo⟩
  have hR : Arc m b A.2 e := ⟨(hO true).1, (hO true).2.1, he, hRo⟩
  have lP := hP.line hm
  have lR := hR.line hm
  refine ⟨d, e, hP, hR, ?_⟩
  have mid : ∀ j : ℤ, Disjoint (L m A.1 '' Ioo 0 1) (D j (L m A.2) '' Ioo 0 1) := by
    intro j
    rw [disjoint_left]
    rintro z hz ⟨t, ht, hzt⟩
    refine disjoint_left.1 (hdis j) ((hP.mem_open _).2 ⟨z, hz, rfl⟩) ?_
    exact ⟨pt (L m A.2 t), (hR.mem_open _).2 ⟨_, ⟨t, ht, rfl⟩, rfl⟩, congrArg pt hzt⟩
  have notL : ∀ (p q : ℝ → ℂ) (hp hp' hq hq' : ℝ), Line m p hp hp' → Line m q hq hq' →
      Disjoint (range p) (range q) → range p ⊆ closure (downSet q) → Lt p q := by
    intro p q _ _ _ _ lp lq hd' hcl z hz
    have h1 : z ∈ upSet q ∪ downSet q := by
      rw [lq.proper.sides.2.2.2.1]; exact disjoint_left.1 hd' hz
    refine h1.resolve_left fun hu => ?_
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 (hcl hz) _ lq.proper.sides.1 hu
    exact disjoint_left.1 lq.proper.sides.2.2.1 hy hy'
  have C0 := hC 0
  have C1 := hC (-1)
  have E0 : (tr (xline m A.1) 0).pos = L m A.1 := D_zero (L m A.1)
  have E1 : (tr (xline m A.1) (-1+1)).pos = L m A.1 := D_zero (L m A.1)
  have F0 : (tr (xline m A.2) 0).pos = L m A.2 := D_zero (L m A.2)
  have F1 : (tr (xline m A.2) (-1)).pos = D (-1) (L m A.2) := rfl
  constructor
  · refine notL _ _ _ _ _ _ (lR.translate (-1)) lP ?_ ?_
    · refine (lR.translate (-1)).disj lP hm ?_ ?_ (mid (-1)).symm
      · push_cast; intro h3; linarith [hab.2]
      · push_cast
        intro h3
        refine C1.2.2.2 (shared_of_right _ _ (fun t ht => ?_) rfl rfl)
        change D (-1) (L m A.2) t = (tr (xline m A.1) (-1+1)).pos t
        rw [E1, (lR.translate (-1)).right t ht, lP.right t ht]
        rw [← h3]
        push_cast
        ring
    · have h3 := C1.2.1.2.2.1
      change range (D (-1) (L m A.2)) ⊆ closure (downSet ((tr (xline m A.1) (-1+1)).pos)) at h3
      rwa [E1] at h3
  · refine notL _ _ _ _ _ _ lP lR ?_ ?_
    · have h0 := mid 0
      rw [D_zero] at h0
      refine lP.disj lR hm (by intro h3; linarith [hab.1]) ?_ h0
      intro h3
      refine C0.2.2.1 (shared_of_right _ _ (fun t ht => ?_) rfl rfl)
      rw [E0, F0, lP.right t ht, lR.right t ht, h3]
    · have h3 := C0.1.2.2.1
      change range ((tr (xline m A.1) 0).pos) ⊆
        closure (downSet ((tr (xline m A.2) 0).pos)) at h3
      rwa [E0, F0] at h3

/-! ## The chain -/

/-- Two second arcs with a common first arc; `fP`, `fR` are the ends kept along the chain. -/
def Adj (m a b : ℝ) (E : Bool → Set Sph) (fP fR : Sph) (R R' : Curve) : Prop :=
  ∃ P : Curve, P.finish = fP ∧ R.finish = fR ∧ Good m a b E (P, R) ∧ Good m a b E (P, R')

theorem chain_of_adj {m a b : ℝ} {E : Bool → Set Sph} {fP fR : Sph} {R R' : Curve}
    (h : Relation.ReflTransGen (Adj m a b E fP fR) R R') :
    ∃ (N : ℕ) (r s : ℕ → Curve), r 0 = R ∧ r N = R' ∧
      ∀ k < N, Good m a b E (s k, r k) ∧ Good m a b E (s k, r (k+1)) ∧
        (s k).finish = fP ∧ (r k).finish = fR := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun _ => R', fun _ => R', rfl, rfl, fun k hk => (Nat.not_lt_zero k hk).elim⟩
  | @head x y h1 _ ih =>
    obtain ⟨N, r, s, h0, hN, hs⟩ := ih
    obtain ⟨P, f1, f2, g1, g2⟩ := h1
    refine ⟨N+1, fun k => match k with | 0 => x | j+1 => r j, fun k => match k with | 0 => P | j+1 => s j,
      rfl, hN, fun k hk => ?_⟩
    cases k with
    | zero => exact ⟨g1, by change Good m a b E (P, r 0); rw [h0]; exact g2, f1, f2⟩
    | succ k => exact hs k (by omega)

theorem chain (hP : Planar) (m a b : ℝ) (hm : 0 < m) (hab : b - a ∈ Ioo 0 fullTurn)
    (E : Bool → Set Sph) (hE : ∀ s, E s ⊆ oneEdge m) (hr : ∀ s, IsPreconnected (E s))
    (hmod : ∀ y z : ℝ, pt ((m:ℂ) + (y:ℂ) * Complex.I) ∈ E false →
      pt ((m:ℂ) + (z:ℂ) * Complex.I) ∈ E true → ∀ k : ℤ, y ≠ z + fullTurn * k)
    (A A' : Curve × Curve) (hA : Good m a b E A) (hA' : Good m a b E A') :
    ∃ (N : ℕ) (r s : ℕ → Curve), r 0 = A.2 ∧ r N = A'.2 ∧
      ∀ k < N, Good m a b E (s k, r k) ∧ Good m a b E (s k, r (k+1)) ∧
        (s k).finish = A.1.finish ∧ (r k).finish = A.2.finish := by
  apply chain_of_adj
  have hπ := one_lt_half
  set T := {y : ℝ | pt ((m:ℂ) + (y:ℂ) * Complex.I) ∈ E true} with hT
  obtain ⟨d, e0, hA1, hA2, hA3, hA4⟩ := lines_of_good hm hab hE hA
  obtain ⟨d', eq, hB1, hB2, hB3, hB4⟩ := lines_of_good hm hab hE hA'
  have hdE : pt ((m:ℂ) + (d:ℂ) * Complex.I) ∈ E false := hA1.2.2.1 ▸ hA.1.2.1
  have he0T : e0 ∈ T := by
    change pt _ ∈ E true
    rw [← hA2.2.2.1]; exact hA.1.2.2
  have heqT : eq ∈ T := by
    change pt _ ∈ E true
    rw [← hB2.2.2.1]; exact hA'.1.2.2
  have hTc : IsPreconnected T := by
    have h1 : T = (fun p => (value p).im) '' E true := by
      ext y
      constructor
      · intro hy
        refine ⟨_, hy, ?_⟩
        simp [value, pt]
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨z, hz, rfl⟩ := hE true hp
        have h2 : (m:ℂ) + ((value (pt z)).im : ℂ) * Complex.I = z := by
          apply Complex.ext <;> simp [value, pt, show z.re = m from hz]
        change pt _ ∈ E true
        rw [h2]; exact hp
    rw [h1]
    refine (hr true).image _ ?_
    intro p hp
    obtain ⟨z, -, rfl⟩ := hE true hp
    have h2 : ContinuousAt value (pt z) :=
      (OnePoint.isOpenEmbedding_coe.continuousAt_iff).1 continuousAt_id
    exact (Complex.continuous_im.continuousAt.comp h2).continuousWithinAt
  -- the end of the first arc and the next turn of it enclose all ends of second arcs
  have hd0 : d < e0 ∧ e0 < d + fullTurn := by
    have l1 := hA1.line hm
    have l2 := hA2.line hm
    have h1 := (Lt.all l1 l2 hm hA4).1
    have h2 := (Lt.all (l2.translate (-1)) l1 hm hA3).1
    push_cast at h2
    exact ⟨h1, by linarith⟩
  have hwin : ∀ y ∈ T, d < y ∧ y < d + fullTurn := by
    intro y hy
    constructor
    · by_contra hc
      have h1 : d ∈ T := hTc.ordConnected.out hy he0T ⟨not_lt.1 hc, hd0.1.le⟩
      exact hmod d d hdE h1 0 (by simp)
    · by_contra hc
      have h1 : d + fullTurn ∈ T := hTc.ordConnected.out he0T hy ⟨hd0.2.le, not_lt.1 hc⟩
      exact hmod d (d + fullTurn) hdE h1 (-1) (by push_cast; ring)
  -- good second arcs
  set Rok : Curve → ℝ → Prop := fun R e => e ∈ T ∧ Arc m b R e ∧ Lt (D (-1) (L m R)) (L m R)
  have hadj : ∀ R e R' e', Rok R e → Rok R' e' → Lt (D (-1) (L m R)) (L m R') →
      Lt (D (-1) (L m R')) (L m R) → e = e0 → Adj m a b E A.1.finish A.2.finish R R' := by
    rintro R e R' e' ⟨heT, hR, hRs⟩ ⟨heT', hR', hRs'⟩ h12 h21 hee
    have l := hR.line hm
    have l' := hR'.line hm
    have w := hwin e heT
    have w' := hwin e' heT'
    have lm := l.translate (-1)
    have lm' := l'.translate (-1)
    set F := Lc (D (-1) (L m R)) ∪ Lc (D (-1) (L m R'))
    set G := Uc (L m R) ∪ Uc (L m R')
    have hFG : Disjoint F G := by
      refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨?_, ?_⟩,
        disjoint_union_right.2 ⟨?_, ?_⟩⟩
      · exact disj_Lc_Uc lm l hm hRs
      · exact disj_Lc_Uc lm l' hm h12
      · exact disj_Lc_Uc lm' l hm h21
      · exact disj_Lc_Uc lm' l' hm hRs'
    obtain ⟨B1, hB1F, -⟩ := lm.bdd_sides hm
    obtain ⟨B2, hB2F, -⟩ := lm'.bdd_sides hm
    obtain ⟨B3, -, hB3G⟩ := l.bdd_sides hm
    obtain ⟨B4, -, hB4G⟩ := l'.bdd_sides hm
    have F0 : ∀ z : ℂ, z.re ≤ 0 → (z ∈ F ↔ z.im ≤ b - fullTurn) := by
      intro z hz
      change z ∈ Lc (D (-1) (L m R)) ∨ z ∈ Lc (D (-1) (L m R')) ↔ _
      rw [(lm.side_left hm hz).1, (lm'.side_left hm hz).1, or_self]
      push_cast
      constructor <;> intro h <;> linarith
    have F1 : ∀ z : ℂ, m ≤ z.re → (z ∈ F ↔ z.im ≤ max e e' - fullTurn) := by
      intro z hz
      change z ∈ Lc (D (-1) (L m R)) ∨ z ∈ Lc (D (-1) (L m R')) ↔ _
      rw [(lm.side_right hm hz).1, (lm'.side_right hm hz).1, ← max_sub_sub_right, le_max_iff]
      push_cast
      simp only [mul_neg_one, ← sub_eq_add_neg]
    have G0 : ∀ z : ℂ, z.re ≤ 0 → (z ∈ G ↔ b ≤ z.im) := by
      intro z hz
      change z ∈ Uc (L m R) ∨ z ∈ Uc (L m R') ↔ _
      rw [(l.side_left hm hz).2, (l'.side_left hm hz).2, or_self]
    have G1 : ∀ z : ℂ, m ≤ z.re → (z ∈ G ↔ min e e' ≤ z.im) := by
      intro z hz
      change z ∈ Uc (L m R) ∨ z ∈ Uc (L m R') ↔ _
      rw [(l.side_right hm hz).2, (l'.side_right hm hz).2, min_le_iff]
    have hd1 : d ∈ Ioo (max e e' - fullTurn) (min e e') := by
      refine ⟨?_, lt_min w.1 w'.1⟩
      have := max_lt w.2 w'.2
      linarith
    obtain ⟨s, hs, hav⟩ := arc_between hP hm
      ((isClosed_Lc lm.proper).union (isClosed_Lc lm'.proper))
      ((isClosed_Uc l.proper).union (isClosed_Uc l'.proper)) hFG F0 F1 G0 G1
      ⟨max B1 B2, fun z hz => hz.elim (fun h => le_max_of_le_left (hB1F z h))
        (fun h => le_max_of_le_right (hB2F z h))⟩
      ⟨min (-B3) (-B4), fun z hz => hz.elim (fun h => min_le_of_left_le (hB3G z h))
        (fun h => min_le_of_right_le (hB4G z h))⟩
      (y0 := a) ⟨by linarith [hab.2], by linarith [hab.1]⟩ hd1
    have ls := hs.line hm
    have up : ∀ k : ℝ → ℂ, ProperLine k → (∀ z ∈ range (L m s), z ∉ Lc k) → range (L m s) ⊆ upSet k :=
      fun k _ h z hz => not_not.1 (h z hz)
    have dn : ∀ k : ℝ → ℂ, (∀ z ∈ range (L m s), z ∉ Uc k) → range (L m s) ⊆ downSet k :=
      fun k h z hz => not_not.1 (h z hz)
    have s1 : Lt (D (-1) (L m R)) (L m s) :=
      Lt.of_above lm ls hm (up _ lm.proper fun z hz h => (hav z hz).1 (Or.inl h))
    have s2 : Lt (D (-1) (L m R')) (L m s) :=
      Lt.of_above lm' ls hm (up _ lm'.proper fun z hz h => (hav z hz).1 (Or.inr h))
    have s3 : Lt (L m s) (L m R) := dn _ fun z hz h => (hav z hz).2 (Or.inl h)
    have s4 : Lt (L m s) (L m R') := dn _ fun z hz h => (hav z hz).2 (Or.inr h)
    have hsE : s.finish ∈ E false := by rw [hs.2.2.1]; exact hdE
    have f1 : s.finish = A.1.finish := by rw [hs.2.2.1, hA1.2.2.1]
    have f2 : R.finish = A.2.finish := by rw [hR.2.2.1, hA2.2.2.1, hee]
    refine ⟨s, f1, f2, good_of_lines hm hs hR hsE ?_ s1 s3, good_of_lines hm hs hR' hsE ?_ s2 s4⟩
    · rw [hR.2.2.1]; exact heT
    · rw [hR'.2.2.1]; exact heT'
  -- the target
  have rokA : Rok A.2 e0 := ⟨he0T, hA2, Lt.trans (hA1.line hm) (hA2.line hm) hm hA3 hA4⟩
  have rokB : Rok A'.2 eq := ⟨heqT, hB2, Lt.trans (hB1.line hm) (hB2.line hm) hm hB3 hB4⟩
  set q := L m A'.2 with hq
  have lq : Line m q b eq := hB2.line hm
  have qs : Lt (D (-1) q) q := rokB.2.2
  have main : ∀ n : ℕ, ∀ (p r : ℕ) (R : Curve), p + r = n → 1 ≤ p → 1 ≤ r → Rok R e0 →
      Lt (D (-(p:ℤ)) q) (L m R) → Lt (L m R) (D (r:ℤ) q) →
      Relation.ReflTransGen (Adj m a b E A.1.finish A.2.finish) R A'.2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro p r R hn hp hr' hRok hlo hhi
    set e := e0 with hee
    obtain ⟨heT, hR, hRs⟩ := hRok
    have l := hR.line hm
    by_cases hbase : p = 1 ∧ r = 1
    · refine Relation.ReflTransGen.single (hadj R e A'.2 eq ⟨heT, hR, hRs⟩ rokB ?_ ?_ hee)
      · have h0 : Lt (D 0 (L m R)) (D 1 q) := by
          rw [D_zero]; rw [hbase.2] at hhi; simpa using hhi
        have := Lt.shift' lq h0 (-1) (-1) 0 (by ring) (by ring)
        rwa [D_zero] at this
      · rw [hbase.1] at hlo; simpa using hlo
    obtain ⟨p', hp'⟩ : ∃ p' : ℕ, p' = max (p-1) 1 := ⟨_, rfl⟩
    obtain ⟨r', hr''⟩ : ∃ r' : ℕ, r' = max (r-1) 1 := ⟨_, rfl⟩
    have hp1 : 1 ≤ p' := by omega
    have hr1 : 1 ≤ r' := by omega
    have w := hwin e heT
    have wq := hwin eq heqT
    have lm := l.translate (-1)
    have lup := l.translate 1
    have qlo := lq.translate (-(p':ℤ))
    have qhi := lq.translate (r':ℤ)
    have qmid := lq.translate ((r':ℤ)-1)
    have C1 : Lt (D (-1) (L m R)) (D 1 (L m R)) := Lt.iterate l hm hRs (by norm_num)
    have C2 : Lt (D (-1) (L m R)) (D (r':ℤ) q) := by
      have h0 : Lt (D 0 (L m R)) (D ((r':ℤ)+1) q) := by
        rw [D_zero]
        exact Lt.iterate_le lq hm qs (by omega : (r:ℤ) ≤ r'+1) hhi
      exact Lt.shift' lq h0 (-1) (-1) r' (by ring) (by ring)
    have C3 : Lt (D (-(p':ℤ)) q) (D 1 (L m R)) := by
      have h0 : Lt (D (-(p':ℤ)-1) q) (D 0 (L m R)) := by
        rw [D_zero]
        exact Lt.le_iterate lq hm qs l (by omega : -(p':ℤ)-1 ≤ -(p:ℤ)) hlo
      exact Lt.shift' l h0 1 (-(p':ℤ)) 1 (by ring) (by ring)
    have C4 : Lt (D (-(p':ℤ)) q) (D (r':ℤ) q) := Lt.iterate lq hm qs (by omega)
    have C5 : Lt (L m R) (D 1 (L m R)) := by
      have := Lt.iterate l hm hRs (i := 0) (k := 1) (by norm_num)
      rwa [D_zero] at this
    have C6 : Lt (D ((r':ℤ)-1) q) (D (r':ℤ) q) := Lt.iterate lq hm qs (by omega)
    have hpR : (1:ℝ) ≤ p' := by exact_mod_cast hp1
    have hrR : (1:ℝ) ≤ r' := by exact_mod_cast hr1
    have hpt : fullTurn ≤ fullTurn * p' := by
      simpa using mul_le_mul_of_nonneg_left hpR fullTurn_pos.le
    have hrt : fullTurn ≤ fullTurn * r' := by
      simpa using mul_le_mul_of_nonneg_left hrR fullTurn_pos.le
    have hrt0 : 0 ≤ fullTurn * ((r':ℝ) - 1) := mul_nonneg fullTurn_pos.le (by linarith)
    have hlow : eq - fullTurn * p' < e := by linarith [wq.2, w.1]
    have hhigh : e < eq + fullTurn * r' := by linarith [w.2, wq.1]
    obtain ⟨ε1, hε1, n1⟩ := l.near hm
    obtain ⟨ε2, hε2, n2⟩ := lm.near hm
    obtain ⟨ε3, hε3, n3⟩ := qlo.near hm
    obtain ⟨ε, hε, h1, h2, h3, h4, h5'⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε1 ∧ ε ≤ ε2 ∧ ε ≤ ε3 ∧ ε < m/2 ∧
        ε ≤ 1/2 := by
      refine ⟨min (min ε1 ε2) (min ε3 (min (m/4) (1/2))), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact lt_min (lt_min hε1 hε2) (lt_min hε3 (lt_min (by linarith) (by norm_num)))
      · exact le_trans (min_le_left _ _) (min_le_left _ _)
      · exact le_trans (min_le_left _ _) (min_le_right _ _)
      · exact le_trans (min_le_right _ _) (min_le_left _ _)
      · exact lt_of_le_of_lt (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
          (by linarith)
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    obtain ⟨δ1, hδ1, hδm, m1⟩ := l.near_right hm
    obtain ⟨δ2, hδ2, -, m2⟩ := lm.near_right hm
    obtain ⟨δ3, hδ3, -, m3⟩ := qlo.near_right hm
    obtain ⟨δ4, hδ4, -, m4⟩ := lup.near_right hm
    obtain ⟨δ5, hδ5, -, m5⟩ := qhi.near_right hm
    obtain ⟨δ, hδ, d1, d2, d3, d4, d5⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ1 ∧ δ ≤ δ2 ∧ δ ≤ δ3 ∧
        δ ≤ δ4 ∧ δ ≤ δ5 := by
      refine ⟨min (min δ1 δ2) (min δ3 (min δ4 δ5)), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact lt_min (lt_min hδ1 hδ2) (lt_min hδ3 (lt_min hδ4 hδ5))
      · exact le_trans (min_le_left _ _) (min_le_left _ _)
      · exact le_trans (min_le_left _ _) (min_le_right _ _)
      · exact le_trans (min_le_right _ _) (min_le_left _ _)
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have hδm' : δ < m/2 := lt_of_le_of_lt d1 hδm
    set N : Set ℂ := ({z | z.im ≤ b - ε} ∪ {z | ε ≤ z.re}) ∩ {z | z.re ≤ m - δ}
    set H0 : Set ℂ := {z | z.re ≤ ε} ∩ {z | b + fullTurn - ε ≤ z.im}
    set H1 : Set ℂ := {z | m - δ ≤ z.re} ∩ {z | e + 1 ≤ z.im}
    set H2 : Set ℂ := {z | m - δ ≤ z.re} ∩ {z | z.im ≤ e - 1}
    set F := Lc (D (-1) (L m R)) ∪ Lc (D (-(p':ℤ)) q) ∪ (Lc (L m R) ∩ Lc (D ((r':ℤ)-1) q) ∩ N) ∪ H2
      with hF
    set G := Uc (D 1 (L m R)) ∪ Uc (D (r':ℤ) q) ∪ H0 ∪ H1 with hG
    have hN : IsClosed N := ((isClosed_le Complex.continuous_im continuous_const).union
      (isClosed_le continuous_const Complex.continuous_re)).inter
      (isClosed_le Complex.continuous_re continuous_const)
    have hH0 : IsClosed H0 := (isClosed_le Complex.continuous_re continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_im)
    have hH1 : IsClosed H1 := (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le continuous_const Complex.continuous_im)
    have hH2 : IsClosed H2 := (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le Complex.continuous_im continuous_const)
    have hFc : IsClosed F := (((isClosed_Lc lm.proper).union (isClosed_Lc qlo.proper)).union
      (((isClosed_Lc l.proper).inter (isClosed_Lc qmid.proper)).inter hN)).union hH2
    have hGc : IsClosed G := (((isClosed_Uc lup.proper).union (isClosed_Uc qhi.proper)).union
      hH0).union hH1
    have hFG : Disjoint F G := by
      have T1 : Disjoint (Lc (D (-1) (L m R))) H0 := by
        rw [disjoint_left]
        rintro z hz ⟨hz1, hz2⟩
        have := n2 z hz (le_trans hz1 h2)
        change b + fullTurn - ε ≤ z.im at hz2
        push_cast at this
        linarith
      have T2 : Disjoint (Lc (D (-(p':ℤ)) q)) H0 := by
        rw [disjoint_left]
        rintro z hz ⟨hz1, hz2⟩
        have h6 := n3 z hz (le_trans hz1 h3)
        change b + fullTurn - ε ≤ z.im at hz2
        push_cast at h6
        linarith
      have T3 : Disjoint (Lc (L m R)) H0 := by
        rw [disjoint_left]
        rintro z hz ⟨hz1, hz2⟩
        have := n1 z hz (le_trans hz1 h1)
        change b + fullTurn - ε ≤ z.im at hz2
        linarith
      have U1 : Disjoint (Lc (D (-1) (L m R))) H1 := by
        rw [disjoint_left]
        rintro z hz ⟨hz1, hz2⟩
        change m - δ ≤ z.re at hz1
        change e + 1 ≤ z.im at hz2
        have := (m2 z (by linarith)).1 hz
        push_cast at this
        linarith
      have U2 : Disjoint (Lc (D (-(p':ℤ)) q)) H1 := by
        rw [disjoint_left]
        rintro z hz ⟨hz1, hz2⟩
        change m - δ ≤ z.re at hz1
        change e + 1 ≤ z.im at hz2
        have := (m3 z (by linarith)).1 hz
        push_cast at this
        linarith
      have U3 : Disjoint (Lc (L m R)) H1 := by
        rw [disjoint_left]
        rintro z hz ⟨hz1, hz2⟩
        change m - δ ≤ z.re at hz1
        change e + 1 ≤ z.im at hz2
        have := (m1 z (by linarith)).1 hz
        linarith
      have V1 : Disjoint H2 (Uc (D 1 (L m R))) := by
        rw [disjoint_left]
        rintro z ⟨hz1, hz2⟩ hz
        change m - δ ≤ z.re at hz1
        change z.im ≤ e - 1 at hz2
        have := (m4 z (by linarith)).2 hz
        push_cast at this
        linarith
      have V2 : Disjoint H2 (Uc (D (r':ℤ) q)) := by
        rw [disjoint_left]
        rintro z ⟨hz1, hz2⟩ hz
        change m - δ ≤ z.re at hz1
        change z.im ≤ e - 1 at hz2
        have := (m5 z (by linarith)).2 hz
        push_cast at this
        linarith
      have V3 : Disjoint H2 H0 := by
        rw [disjoint_left]
        rintro z ⟨hz1, -⟩ ⟨hz2, -⟩
        change m - δ ≤ z.re at hz1
        change z.re ≤ ε at hz2
        linarith
      have V4 : Disjoint H2 H1 := by
        rw [disjoint_left]
        rintro z ⟨-, hz1⟩ ⟨-, hz2⟩
        change z.im ≤ e - 1 at hz1
        change e + 1 ≤ z.im at hz2
        linarith
      have sub1 : Lc (L m R) ∩ Lc (D ((r':ℤ)-1) q) ∩ N ⊆ Lc (L m R) :=
        inter_subset_left.trans inter_subset_left
      have sub2 : Lc (L m R) ∩ Lc (D ((r':ℤ)-1) q) ∩ N ⊆ Lc (D ((r':ℤ)-1) q) :=
        inter_subset_left.trans inter_subset_right
      refine disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact disjoint_union_right.2 ⟨disjoint_union_right.2 ⟨disjoint_union_right.2
          ⟨disj_Lc_Uc lm lup hm C1, disj_Lc_Uc lm qhi hm C2⟩, T1⟩, U1⟩
      · exact disjoint_union_right.2 ⟨disjoint_union_right.2 ⟨disjoint_union_right.2
          ⟨disj_Lc_Uc qlo lup hm C3, disj_Lc_Uc qlo qhi hm C4⟩, T2⟩, U2⟩
      · exact disjoint_union_right.2 ⟨disjoint_union_right.2 ⟨disjoint_union_right.2
          ⟨(disj_Lc_Uc l lup hm C5).mono_left sub1, (disj_Lc_Uc qmid qhi hm C6).mono_left sub2⟩,
          T3.mono_left sub1⟩, U3.mono_left sub1⟩
      · exact disjoint_union_right.2 ⟨disjoint_union_right.2 ⟨disjoint_union_right.2
          ⟨V1, V2⟩, V3⟩, V4⟩
    have F0 : ∀ z : ℂ, z.re ≤ 0 → (z ∈ F ↔ z.im ≤ b - ε) := by
      intro z hz
      have h7 : z ∉ H2 := fun h => by
        have h8 : m - δ ≤ z.re := h.1
        linarith
      have h9 : z.re ≤ m - δ := by linarith
      change (((z ∈ Lc (D (-1) (L m R)) ∨ z ∈ Lc (D (-(p':ℤ)) q)) ∨
        ((z ∈ Lc (L m R) ∧ z ∈ Lc (D ((r':ℤ)-1) q)) ∧
          ((z.im ≤ b - ε ∨ ε ≤ z.re) ∧ z.re ≤ m - δ))) ∨ z ∈ H2) ↔ _
      simp only [h7, or_false, h9, and_true]
      rw [(lm.side_left hm hz).1, (qlo.side_left hm hz).1, (l.side_left hm hz).1,
        (qmid.side_left hm hz).1]
      push_cast
      constructor
      · rintro ((h | h) | ⟨-, h | h⟩)
        · linarith
        · linarith
        · exact h
        · linarith
      · intro h
        exact Or.inr ⟨⟨by linarith, by linarith⟩, Or.inl h⟩
    set a1 := max (max (e - fullTurn) (eq - fullTurn * p')) (e - 1) with ha1
    have F1 : ∀ z : ℂ, m ≤ z.re → (z ∈ F ↔ z.im ≤ a1) := by
      intro z hz
      have h9 : ¬ z.re ≤ m - δ := by intro h; linarith
      have h7 : z ∈ H2 ↔ z.im ≤ e - 1 := ⟨fun h => h.2, fun h => ⟨show m - δ ≤ z.re by linarith, h⟩⟩
      change (((z ∈ Lc (D (-1) (L m R)) ∨ z ∈ Lc (D (-(p':ℤ)) q)) ∨
        ((z ∈ Lc (L m R) ∧ z ∈ Lc (D ((r':ℤ)-1) q)) ∧
          ((z.im ≤ b - ε ∨ ε ≤ z.re) ∧ z.re ≤ m - δ))) ∨ z ∈ H2) ↔ _
      simp only [h9, and_false, or_false]
      rw [(lm.side_right hm hz).1, (qlo.side_right hm hz).1, h7, ha1, le_max_iff, le_max_iff]
      push_cast
      simp only [mul_neg_one, mul_neg, ← sub_eq_add_neg, mul_one]
    have G0 : ∀ z : ℂ, z.re ≤ 0 → (z ∈ G ↔ b + fullTurn - ε ≤ z.im) := by
      intro z hz
      have h7 : z ∉ H1 := fun h => by
        have h8 : m - δ ≤ z.re := h.1
        linarith
      change (((z ∈ Uc (D 1 (L m R)) ∨ z ∈ Uc (D (r':ℤ) q)) ∨
        (z.re ≤ ε ∧ b + fullTurn - ε ≤ z.im)) ∨ z ∈ H1) ↔ _
      simp only [h7, or_false]
      rw [(lup.side_left hm hz).2, (qhi.side_left hm hz).2]
      push_cast
      constructor
      · rintro ((h | h) | h)
        · linarith
        · linarith
        · exact h.2
      · intro h
        exact Or.inr ⟨le_trans hz hε.le, h⟩
    set c1 := min (min (e + fullTurn) (eq + fullTurn * r')) (e + 1) with hc1
    have G1 : ∀ z : ℂ, m ≤ z.re → (z ∈ G ↔ c1 ≤ z.im) := by
      intro z hz
      have h7 : z ∈ H1 ↔ e + 1 ≤ z.im := ⟨fun h => h.2, fun h => ⟨show m - δ ≤ z.re by linarith, h⟩⟩
      have h6 : ¬ z.re ≤ ε := by intro h; linarith
      change (((z ∈ Uc (D 1 (L m R)) ∨ z ∈ Uc (D (r':ℤ) q)) ∨
        (z.re ≤ ε ∧ b + fullTurn - ε ≤ z.im)) ∨ z ∈ H1) ↔ _
      simp only [h6, false_and, or_false]
      rw [(lup.side_right hm hz).2, (qhi.side_right hm hz).2, h7, hc1, min_le_iff, min_le_iff]
      push_cast
      simp only [mul_one]
    have hy1m : e ∈ Ioo a1 c1 := by
      constructor
      · exact max_lt (max_lt (by linarith [fullTurn_pos]) hlow) (by linarith)
      · exact lt_min (lt_min (by linarith [fullTurn_pos]) hhigh) (by linarith)
    obtain ⟨B1, hB1F, -⟩ := lm.bdd_sides hm
    obtain ⟨B2, hB2F, -⟩ := qlo.bdd_sides hm
    obtain ⟨B3, hB3F, -⟩ := l.bdd_sides hm
    obtain ⟨B4, -, hB4G⟩ := lup.bdd_sides hm
    obtain ⟨B5, -, hB5G⟩ := qhi.bdd_sides hm
    have hFb : ∃ B : ℝ, ∀ z ∈ F, z.im ≤ B := by
      refine ⟨max (max (max B1 B2) B3) (e - 1), fun z hz => ?_⟩
      rcases hz with ((h | h) | h) | h
      · exact le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (hB1F z h)))
      · exact le_max_of_le_left (le_max_of_le_left (le_max_of_le_right (hB2F z h)))
      · exact le_max_of_le_left (le_max_of_le_right (hB3F z h.1.1))
      · exact le_max_of_le_right h.2
    have hGb : ∃ B : ℝ, ∀ z ∈ G, B ≤ z.im := by
      refine ⟨min (min (min (-B4) (-B5)) (b + fullTurn - ε)) (e + 1), fun z hz => ?_⟩
      rcases hz with ((h | h) | h) | h
      · exact min_le_of_left_le (min_le_of_left_le (min_le_of_left_le (hB4G z h)))
      · exact min_le_of_left_le (min_le_of_left_le (min_le_of_right_le (hB5G z h)))
      · exact min_le_of_left_le (min_le_of_right_le h.2)
      · exact min_le_of_right_le h.2
    obtain ⟨s, hs, hav⟩ := arc_between hP hm hFc hGc hFG F0 F1 G0 G1 hFb hGb (y0 := b)
      (y1 := e) ⟨by linarith, by linarith⟩ hy1m
    have ls := hs.line hm
    have s1 : Lt (D (-1) (L m R)) (L m s) :=
      Lt.of_above lm ls hm fun z hz => not_not.1 fun h => (hav z hz).1 (Or.inl (Or.inl (Or.inl h)))
    have s2 : Lt (D (-(p':ℤ)) q) (L m s) :=
      Lt.of_above qlo ls hm fun z hz => not_not.1 fun h => (hav z hz).1 (Or.inl (Or.inl (Or.inr h)))
    have s3 : Lt (L m s) (D 1 (L m R)) :=
      fun z hz => not_not.1 fun h => (hav z hz).2 (Or.inl (Or.inl (Or.inl h)))
    have s4 : Lt (L m s) (D (r':ℤ) q) :=
      fun z hz => not_not.1 fun h => (hav z hz).2 (Or.inl (Or.inl (Or.inr h)))
    have sself : Lt (D (-1) (L m s)) (L m s) := by
      have lsm := ls.translate (-1)
      refine Lt.of_disj lsm ls hm ?_ (by push_cast; linarith [fullTurn_pos])
      rw [disjoint_left]
      rintro x ⟨t, ht⟩ hx
      have hy : deck 1 x ∈ range (L m s) := by
        refine ⟨t, ?_⟩
        rw [← ht]
        change _ = deck 1 (deck (-1) (L m s t))
        rw [deck_deck]; norm_num [deck_zero]
      have x1 : x ∈ downSet (L m R) := by
        have h6 := down_deck lup.proper (fun k => by rw [D_D]; exact (l.translate _).proper) (-1) (s3 hy)
        rw [D_D, deck_deck] at h6
        norm_num [deck_zero, D_zero] at h6
        exact h6
      have x2 : x ∈ downSet (D ((r':ℤ)-1) q) := by
        have h6 := down_deck qhi.proper (fun k => by rw [D_D]; exact (lq.translate _).proper) (-1) (s4 hy)
        rw [D_D, deck_deck] at h6
        have e1 : (-1:ℤ) + r' = r' - 1 := by ring
        norm_num [deck_zero] at h6
        rwa [e1] at h6
      have x3 : x ∉ N := by
        intro h6
        refine (hav x hx).1 (Or.inl (Or.inr ⟨⟨fun hu => ?_, fun hu => ?_⟩, h6⟩))
        · exact disjoint_left.1 l.proper.sides.2.2.1 hu x1
        · exact disjoint_left.1 qmid.proper.sides.2.2.1 hu x2
      rcases le_or_gt x.re (m - δ) with x0 | x0
      · have x4 : b - ε < x.im := not_le.1 fun h => x3 ⟨Or.inl h, x0⟩
        have x5 : x.re < ε := not_le.1 fun h => x3 ⟨Or.inr h, x0⟩
        refine (hav _ hy).2 (Or.inl (Or.inr ⟨?_, ?_⟩))
        · change (deck 1 x).re ≤ ε
          rw [deck_re]; exact x5.le
        · change b + fullTurn - ε ≤ (deck 1 x).im
          rw [deck_im]; push_cast; linarith
      · have x4 : e - 1 < x.im := not_le.1 fun h =>
          (hav x hx).1 (Or.inr ⟨show m - δ ≤ x.re from x0.le, h⟩)
        refine (hav _ hy).2 (Or.inr ⟨?_, ?_⟩)
        · change m - δ ≤ (deck 1 x).re
          rw [deck_re]; exact x0.le
        · change e + 1 ≤ (deck 1 x).im
          rw [deck_im]; push_cast; linarith
    have rok : Rok s e := ⟨heT, hs, sself⟩
    have s5 : Lt (D (-1) (L m s)) (L m R) := by
      have h0 : Lt (D 0 (L m s)) (D 1 (L m R)) := by rwa [D_zero]
      have := Lt.shift' l h0 (-1) (-1) 0 (by ring) (by ring)
      rwa [D_zero] at this
    have step := hadj R e s e ⟨heT, hR, hRs⟩ rok s1 s5 hee
    exact Relation.ReflTransGen.head step
      (ih (p' + r') (by omega) p' r' s rfl hp1 hr1 rok s2 s4)
  -- the two translates which enclose the first arc
  have l := hA2.line hm
  have w := hwin e0 he0T
  have wq := hwin eq heqT
  obtain ⟨B1, hB1b⟩ := l.bdd hm
  obtain ⟨B2, hB2b⟩ := lq.bdd hm
  obtain ⟨n, hn⟩ := exists_nat_gt (B1 + B2)
  set p := n + 1
  have hpn : B1 + B2 < fullTurn * (p:ℝ) := by
    have h1 : (n:ℝ) ≤ fullTurn * (p:ℝ) := by
      have h2 : (1:ℝ) * (n:ℝ) ≤ fullTurn * (p:ℝ) := by
        refine mul_le_mul (by linarith) ?_ (Nat.cast_nonneg n) fullTurn_pos.le
        simp [p]
      simpa using h2
    linarith
  have hp1 : (1:ℝ) ≤ p := by simp [p]
  have hpt : fullTurn ≤ fullTurn * (p:ℝ) := by
    simpa using mul_le_mul_of_nonneg_left hp1 fullTurn_pos.le
  have far : ∀ j : ℤ, B1 + B2 < |fullTurn * (j:ℝ)| →
      Disjoint (D j q '' Ioo 0 1) (L m A.2 '' Ioo 0 1) := by
    intro j hj
    rw [disjoint_left]
    rintro z ⟨t, -, rfl⟩ ⟨u, -, hu⟩
    have h1 := congrArg Complex.im hu
    change _ = (deck j (q t)).im at h1
    rw [deck_im] at h1
    have h2 := abs_le.1 (hB1b u)
    have h3 := abs_le.1 (hB2b t)
    change -B1 ≤ (L m A.2 u).im ∧ (L m A.2 u).im ≤ B1 at h2
    have h4 : |fullTurn * (j:ℝ)| ≤ B1 + B2 := abs_le.2 ⟨by linarith [h2.1, h3.2], by linarith [h2.2, h3.1]⟩
    linarith
  have habs : |fullTurn * (p:ℝ)| = fullTurn * p := abs_of_nonneg (le_trans fullTurn_pos.le hpt)
  have lo : Lt (D (-(p:ℤ)) q) (L m A.2) := by
    have lq' := lq.translate (-(p:ℤ))
    have hc : ((-(p:ℤ) : ℤ) : ℝ) = -(p:ℝ) := by push_cast; ring
    refine Lt.of_disj lq' l hm (lq'.disj l hm ?_ ?_ (far _ ?_)) ?_
    · rw [hc, mul_neg]; intro h; linarith [fullTurn_pos]
    · rw [hc, mul_neg]; intro h; linarith [w.1, wq.2]
    · rw [hc, mul_neg, abs_neg, habs]; exact hpn
    · rw [hc, mul_neg]; linarith [w.1, wq.2]
  have hi : Lt (L m A.2) (D (p:ℤ) q) := by
    have lq' := lq.translate (p:ℤ)
    have hc : (((p:ℤ) : ℤ) : ℝ) = (p:ℝ) := by push_cast; ring
    refine Lt.of_disj l lq' hm (l.disj lq' hm ?_ ?_ (far _ ?_).symm) ?_
    · rw [hc]; intro h; linarith [fullTurn_pos]
    · rw [hc]; intro h; linarith [wq.1, w.2]
    · rw [hc, habs]; exact hpn
    · rw [hc]; linarith [wq.1, w.2]
  exact main (p+p) p p A.2 rfl (by simp [p]) (by simp [p]) rokA lo hi

end

end IGBlueprint.Lib.N77_4Chain
