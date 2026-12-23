import IGBlueprint.Lib.N48_4FinCon
import IGBlueprint.Lib.N48_1FinLens

/-!
# Node 48.4: the other sheets

A lens structure `Run` and the shape of the sector move with the deck translations of the logarithmic plane.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function Metric

namespace IGBlueprint.Lib.N48_4Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl Gap
open IGBlueprint.Lib.N36_2Fin (dl dk dk_pk dH dH_apply incident_dl agrees_dl scaled_dl liftMap_dl)

variable {a c a' c' : Passage} {m : ℤ} {T : Set Lens} {B B' : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {l : Lens}

theorem deck_neg (m : ℤ) (z : ℂ) : deck (-m) (deck m z) = z := by simp only [deck]; push_cast; ring

theorem deck_neg' (m : ℤ) (z : ℂ) : deck m (deck (-m) z) = z := by simp only [deck]; push_cast; ring

theorem deck_cont (m : ℤ) : Continuous (deck m) := continuous_id.add continuous_const

theorem deck_reE (m : ℤ) (z : ℂ) : (deck m z).re = z.re := by simp [deck, Complex.mul_re]

theorem dk_neg (m : ℤ) (x : Sph) : dk (-m) (dk m x) = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe w =>
    show pt (N36_2Fin.tw (fullTurn * ((-m : ℤ) : ℝ)) (N36_2Fin.tw (fullTurn * m) w)) = pt w
    rw [show fullTurn * ((-m : ℤ) : ℝ) = -(fullTurn * m) by push_cast; ring, N36_2Fin.tw_neg]

theorem dl_neg (l : Lens) (m : ℤ) : dl (dl l m) (-m) = l := by
  obtain ⟨U, f, t⟩ := l
  have h1 : (⟨deck (-m) '' (deck m '' points U), (dH (-m)).isOpenMap _ ((dH m).isOpenMap _ U.isOpen)⟩ : Window) = U := by
    refine TopologicalSpace.Opens.ext ?_
    show deck (-m) '' (deck m '' points U) = points U
    rw [image_image]
    simp only [deck_neg, image_id']
  have h2 : dk (-m) ∘ (dk m ∘ f) = f := funext fun x => dk_neg m _
  show (⟨_, _, t⟩ : Lens) = _
  congr 1

theorem dl_neg' (l : Lens) (m : ℤ) : dl (dl l (-m)) m = l := by have := dl_neg l (-m); rwa [neg_neg] at this

/-- The passage `a'` is `a` on another sheet. -/
structure Shf (m : ℤ) (a a' : Passage) : Prop where
  pos : a'.pos = deck m ∘ a.pos
  I : a'.I = a.I
  arg : a'.arg = a.arg

theorem Shf.symm (h : Shf m a a') : Shf (-m) a' a :=
  ⟨funext fun t => by rw [h.pos]; exact (deck_neg m _).symm, h.I.symm, h.arg.symm⟩

theorem Shf.range (h : Shf m a a') : range a'.pos = deck m '' range a.pos := by rw [h.pos, range_comp]

theorem Shf.line (h : Shf m a a') (ha : ProperLine a.pos) : ProperLine a'.pos := h.pos ▸ properLine_deck ha m

theorem Shf.sides (h : Shf m a a') (ha : ProperLine a.pos) (z : ℂ) :
    (deck m z ∈ upSet a'.pos ↔ z ∈ upSet a.pos) ∧ (deck m z ∈ downSet a'.pos ↔ z ∈ downSet a.pos) := by
  have := side_deck ha 0 m z
  rw [zero_add, deck_zero_comp, ← h.pos] at this
  exact this

theorem Shf.gap (h : Shf m a a') (h' : Shf m c c') (ha : ProperLine a.pos) (hc : ProperLine c.pos) :
    a'.gapRegion c' = deck m '' a.gapRegion c := by
  ext z
  have h1 := (h.sides ha (deck (-m) z)).1
  have h2 := (h'.sides hc (deck (-m) z)).2
  rw [deck_neg'] at h1 h2
  constructor
  · exact fun hz => ⟨_, ⟨h1.1 hz.1, h2.1 hz.2⟩, deck_neg' m z⟩
  · rintro ⟨w, hw, rfl⟩
    rw [deck_neg] at h1 h2
    exact ⟨h1.2 hw.1, h2.2 hw.2⟩

theorem Str.deck (H : Str a c) (h : Shf m a a') (h' : Shf m c c') : Str a' c' := by
  have hinj : Injective (IGBlueprint.deck m) := fun x y e => by have := congrArg (IGBlueprint.deck (-m)) e; rwa [deck_neg, deck_neg] at this
  refine ⟨h.line H.la, h'.line H.lc, ?_, ?_, ?_, ?_⟩
  · rw [h.pos, h'.pos]; exact N29_9Fin.below_shift H.la H.lc H.h1 m
  · have := N29_9Fin.below_shift H.lc (properLine_deck H.la 1) H.h2 m
    rw [h.pos, h'.pos]
    convert this using 1
    funext t; simp only [comp, IGBlueprint.deck]; push_cast; ring
  · intro u v huv hs
    refine H.na u v huv ?_
    rw [h.pos, h'.pos, image_comp, range_comp] at hs
    exact (image_subset_image_iff hinj).1 hs
  · intro u v huv hs
    refine H.nc u v huv ?_
    rw [h.pos, h'.pos, image_comp, range_comp] at hs
    exact (image_subset_image_iff hinj).1 hs

theorem incident_shf (H : Str a c) (h : Shf m a a') (h' : Shf m c c') (hl : l.incident a c) : (dl l m).incident a' c' :=
  (incident_dl H.la (h.line H.la) H.lc (h'.line H.lc) h.pos h'.pos hl).2

theorem dom_shf (l : Lens) (m : ℤ) : closure (points (dl l m).dom) = IGBlueprint.deck m '' closure (points l.dom) :=
  ((dH m).image_closure _).symm

/-- **A lens structure on another sheet.** -/
theorem Run.deck (H : Run a c T B φ S) (h : Shf m a a') (h' : Shf m c c') (hB : ∀ l ∈ T, B' (dl l m) = B l) :
    Run a' c' {l | dl l (-m) ∈ T} B' (fun l => φ (dl l (-m))) fun s => IGBlueprint.deck m (S s) := by
  have hBl : ∀ l : Lens, dl l (-m) ∈ T → B' l = B (dl l (-m)) := fun l hl => by rw [← hB _ hl, dl_neg']
  have hre : Complex.re ∘ (fun s => IGBlueprint.deck m (S s)) = Complex.re ∘ S := funext fun s => deck_reE m _
  have hs' := H.str.deck h h'
  refine ⟨⟨hs', fun l hl => ?_, fun l hl => ?_, fun l hl l' hl' e => ?_, fun l hl => ?_, (deck_cont m).comp H.cS, hre ▸ H.top,
    hre ▸ H.bot, fun l hl => H.mono _ hl, fun l hl => H.cont _ hl, fun s t hst => ?_, fun l hl l' hl' hy => ?_, fun l hl => ?_⟩, ?_, ?_⟩
  · have := incident_shf H.str h h' (H.inc _ hl)
    rwa [dl_neg'] at this
  · obtain ⟨l₁, h1, h2⟩ := H.all _ (incident_shf hs' h.symm h'.symm hl)
    refine ⟨dl l₁ m, by show dl (dl l₁ m) (-m) ∈ T; rwa [dl_neg], ?_⟩
    show IGBlueprint.deck m '' points l₁.dom = _
    rw [h2]
    show IGBlueprint.deck m '' (IGBlueprint.deck (-m) '' points l.dom) = _
    rw [image_image]; simp only [deck_neg', image_id']
  · have h1 := H.one _ hl _ hl' (congrArg (fun U => IGBlueprint.deck (-m) '' U) e)
    rw [← dl_neg' l m, h1, dl_neg']
  · have h1 := (H.cpt _ hl).image (deck_cont m)
    rwa [← dom_shf, dl_neg'] at h1
  · obtain ⟨l, hl, h1⟩ := H.dens s t hst
    exact ⟨dl l m, by show dl (dl l m) (-m) ∈ T; rwa [dl_neg], by simp only [dl_neg]; exact h1⟩
  · have h1 := H.disj _ hl _ hl' hy
    rw [← dl_neg' l m, h1, dl_neg']
  · rw [hBl l hl]; exact H.ch _ hl
  · intro l hl v hv
    show IGBlueprint.deck m (S (φ (dl l (-m)) v)) = _
    rw [H.path _ hl v hv]
    have h1 := H.lp_packed hl hv
    have h2 : l.chart (exchange ((B' l).run v)) = pt (pk (IGBlueprint.deck m (lp B (dl l (-m)) v))) := by
      rw [← dk_pk, ← packed_eq, h1, ← hBl l hl]
      show _ = dk m (dk (-m) (l.chart _))
      have := dk_neg (-m) (l.chart (exchange ((B' l).run v)))
      rw [neg_neg] at this; exact this.symm
    show _ = unpack (l.chart (exchange ((B' l).run v)))
    rw [h2, unpack_pk]
  · intro s
    rcases H.cov s with ⟨l, hl, h1⟩ | h1
    · exact .inl ⟨dl l m, by show dl (dl l m) (-m) ∈ T; rwa [dl_neg], by simp only [dl_neg]; exact h1⟩
    · refine .inr ⟨?_, ?_⟩
      · rw [h.range]; exact mem_image_of_mem _ h1.1
      · rw [h'.range]; exact mem_image_of_mem _ h1.2

end IGBlueprint.Lib.N48_4Fin
