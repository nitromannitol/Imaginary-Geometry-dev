import IGBlueprint.Lib.N63_5FinExt
import IGBlueprint.Lib.N34_5FinWal
import IGBlueprint.Lib.N36_2FinMks

/-!
# Node 53.1, `HostStep`: a disk and the rays of a mark in the logarithmic plane

`Pln`: a disk of the future at the mark `z` with the mark `u` inside, as a cell between two lines of the logarithmic plane about `z`. It is `Lg` of node
63.5 without the condition that the disk is clean. `one_copy`: a point between the two lines has no other copy in the closed band. `Pln.lift`: the lift of a
ray from `u`: it stays in the closed band, it is in the cell for small times and follows its own line in the end.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2 IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl Gap turn
open IGBlueprint.Lib.N28_4Fin (Nice pos crv Ridge Mat)
open IGBlueprint.Lib.N29_11Fin (line prj Alt)
open IGBlueprint.Lib.N31_6Fin (turn turn_zero exists_turn gapOnce not_up_down not_down_up lifts_differ exp_line)
open IGBlueprint.Lib.N32_1Fin (World pth alt_symm)
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites sheet_pos)
open InteractingSLE.WangWu (jordanIn)

/-- **The disk `l` at `z` with the mark `u` inside, in the logarithmic plane about `z`.** -/
structure Pln (k : ℝ) (E E' : ℂ → PlaneRay) (S : Set ℂ) (δ : ℤ) (A P : Passage) (s₀ s₁ t₀ t₁ : ℝ) (l : Lens) (z u : ℂ) : Prop where
  W : World k E E' S
  hz : z ∈ S
  hu : u ∈ S
  ne : u ≠ z
  alt : Alt (E z) (E' z) δ
  str : Str A P
  eA : A.pos = line (E' z) (-δ)
  eP : P.pos = line (E z) 0
  C : Cell A.pos P.pos s₀ s₁ t₀ t₁
  dom : points l.dom = pk ⁻¹' jordanIn (loop A.pos P.pos s₀ s₁ t₀ t₁)
  cpt : IsCompact (closure (points l.dom))
  um : ∃ α ∈ points l.dom, Complex.exp α + z = u
  val : l.valid
  wal : l.walls A.packedLine P.packedLine

variable {k : ℝ} {q : ℕ → ℂ} {v : ℂ} {L R : ℕ → Ray} {c : Contour} {i m : ℕ} {l : Lens}

theorem pln_of (h2 : 2 < k) (hS : Sites q v) (G : Geo k q L R c) (hl : l.atWalls k (wls (L i) (R i)) .right) (hm : q m ∈ points (l.window (q i)))
    {E E' : ℂ → PlaneRay} (W : World k E E' (range q)) (F : N32_2Fin.Full E E' (range q) c c.through)
    (hE : ∀ i, ∃ j : ℤ, L i = ((E (q i)).addIndex j).sequence) (hE' : ∀ i, ∃ j : ℤ, R i = ((E' (q i)).addIndex j).sequence) :
    ∃ δ A P s₀ s₁ t₀ t₁, Pln k E E' (range q) δ A P s₀ s₁ t₀ t₁ l (q i) (q m) := by
  have hz : q i ∈ range q := mem_range_self i
  obtain ⟨n, hn⟩ := hE i
  obtain ⟨m', hm'⟩ := hE' i
  have nE := W.nL _ hz
  have nE' := W.nR _ hz
  have hwl : wls (L i) (R i) = ((E (q i)).sequence, ((E' (q i)).addIndex (m' - n)).sequence) := by
    rw [hn, hm', N34_5Fin.wls_eq nE]
  obtain ⟨δ, hδ⟩ := W.alt _ hz
  have hmn : m' - n = -δ := N34_5Fin.rel_index W hS.dy F hz hδ hwl (fun h => absurd h2 (not_lt.2 h)) (fun h => G.many h i .right) hl
  set A := (incidentPair k (wls (L i) (R i)) .right).1 with hA
  set P := (incidentPair k (wls (L i) (R i)) .right).2 with hP
  have eA : A.pos = line (E' (q i)) (-δ) := by
    have := sheet_pos nE' (Seed.flow k 0 0) (-π / 2) (m' - n) 0
    rw [add_zero, hmn] at this
    rw [hA, hwl, hmn]; exact this
  have eP : P.pos = line (E (q i)) 0 := by
    have := sheet_pos nE (Seed.flow k 0 0) (π / 2) 0 0
    rw [N26_1Fin.addIndex_zero, add_zero] at this
    rw [hP, hwl]; exact this
  have b1 : Below A.pos P.pos := by
    rw [eA, eP]
    have h := (hδ (-δ)).1
    rw [neg_add_cancel] at h
    exact ⟨h, N29_11Fin.up_sub (N29_11Fin.properLine nE' _) (N29_11Fin.properLine nE _) h⟩
  have b2 : Below P.pos (deck 1 ∘ A.pos) := by
    have e1 : deck 1 ∘ A.pos = line (E' (q i)) (-δ + 1) := by rw [eA]; funext t; exact (N29_11Fin.line_add (E' (q i)) (-δ) 1 t).symm
    rw [e1, eP]
    have h := (hδ (-δ)).2
    rw [neg_add_cancel] at h
    exact ⟨h, N29_11Fin.up_sub (N29_11Fin.properLine nE _) (N29_11Fin.properLine nE' _) h⟩
  have hSt : Str A P := by
    refine ⟨eA ▸ N29_11Fin.properLine nE' _, eP ▸ N29_11Fin.properLine nE _, b1, b2, ?_, ?_⟩
    · rw [eA, eP]
      exact fun u v huv h => W.noRun hz hz _ (N29_11Fin.properLine nE' _).cont (N29_11Fin.prj_line nE' _ _) 0 u v huv h
    · rw [eA, eP]
      exact fun u v huv h => W.sw.noRun hz hz _ (N29_11Fin.properLine nE 0).cont (N29_11Fin.prj_line nE 0 _) _ u v huv h
  obtain ⟨s₀, s₁, t₀, t₁, C⟩ := hSt.cof hl.1
  have hdom : points l.dom = pk ⁻¹' jordanIn (loop A.pos P.pos s₀ s₁ t₀ t₁) := by
    have h1 : pt '' (pk '' points l.dom) = pt '' jordanIn (loop A.pos P.pos s₀ s₁ t₀ t₁) := by rw [← C.room, image_image]; rfl
    rw [← OnePoint.coe_injective.image_injective h1, preimage_image_eq _ pk_injective]
  have hum : ∃ α ∈ points l.dom, Complex.exp α + q i = q m := by
    rw [N34_5FinPrj.points_window, Lens.physical, image_image] at hm
    exact hm
  exact ⟨δ, A, P, s₀, s₁, t₀, t₁, W, hz, mem_range_self m, fun e => (N36_2Fin.later hS G hl hm).ne (congrArg c.through e.symm), hδ, hSt, eA, eP,
    C.cell, hdom, ((G.many h2 i .right).2.2 l hl).1, hum, hl.1.1, hl.1.2.2⟩

namespace Pln
variable {E E' : ℂ → PlaneRay} {S : Set ℂ} {δ : ℤ} {A P : Passage} {s₀ s₁ t₀ t₁ : ℝ} {z u : ℂ}
variable (G : Pln k E E' S δ A P s₀ s₁ t₀ t₁ l z u)
include G

theorem low : downSet (line (E z) (-1)) ⊆ downSet A.pos ∧ downSet A.pos ⊆ downSet P.pos ∧ downSet P.pos ⊆ downSet (line (E' z) (-δ + 1)) := by
  have h1 := (G.alt (-δ - 1)).2
  have h2 := G.alt (-δ)
  rw [show -δ - 1 + δ = -1 by ring, show -δ - 1 + 1 = -δ by ring] at h1
  rw [neg_add_cancel] at h2
  rw [G.eA, G.eP]
  exact ⟨h1, h2⟩

theorem dom_gap : points l.dom ⊆ upSet A.pos ∩ downSet P.pos := fun w hw =>
  pk_image_iff.1 (G.C.inside_gap G.str.la G.str.lc G.str.h1 (by rw [G.dom] at hw; exact hw))

/-- **A point between the two lines has one copy in the closed band.** -/
theorem one_copy {w v : ℂ} (hw : w ∈ upSet A.pos ∩ downSet P.pos) (hu : v ∉ upSet P.pos) (hd : v ∉ downSet A.pos)
    (e : Complex.exp v = Complex.exp w) : v = w := by
  have nE := G.W.nL _ G.hz
  obtain ⟨n, hn⟩ := exists_turn e
  obtain ⟨l1, l2, -⟩ := G.low
  have p1 := N29_11Fin.properLine nE (-1)
  have p0 := N29_11Fin.properLine nE 0
  have h1 : w ∈ N31_6Fin.Gap (E z) (-1) := by
    refine ⟨N29_11Fin.up_sub p1 G.str.la l1 hw.1, ?_⟩
    rw [show (-1 : ℤ) + 1 = 0 by ring, ← G.eP]; exact hw.2
  have h2 : w + turn n ∈ N31_6Fin.Strip (E z) (-1) := by
    rw [← hn]
    refine ⟨(mem_closure_upSet p1).2 fun h => hd (l1 h), ?_⟩
    rw [show (-1 : ℤ) + 1 = 0 by ring]
    exact (mem_closure_downSet p0).2 (by rwa [G.eP] at hu)
  rw [hn, gapOnce _ _ (G.W.hub G.hz) (-1) w n h1 h2, turn_zero, add_zero]

/-- The ray from the mark. -/
def ray (_ : Pln k E E' S δ A P s₀ s₁ t₀ t₁ l z u) (s : Side) : ℝ → ℂ := s.select (pth E u) (pth E' u)

/-- The wall of the disk with the same angle. -/
def wall (_ : Pln k E E' S δ A P s₀ s₁ t₀ t₁ l z u) (s : Side) : ℝ → ℂ := s.select (pth E z) (pth E' z)

/-- The line of this wall. -/
def own (_ : Pln k E E' S δ A P s₀ s₁ t₀ t₁ l z u) (s : Side) : ℝ → ℂ := s.select P.pos A.pos

theorem ridge (s : Side) : Ridge (G.ray s) u := by
  cases s
  · exact G.W.ridge G.hu
  · exact G.W.sw.ridge G.hu

theorem ridge_w (s : Side) : Ridge (G.wall s) z := by
  cases s
  · exact G.W.ridge G.hz
  · exact G.W.sw.ridge G.hz

theorem line_own (s : Side) : ProperLine (G.own s) := by
  cases s
  · exact G.str.lc
  · exact G.str.la

theorem exp_own (s : Side) (t : ℝ) : Complex.exp (G.own s t) + z = G.wall s t := by
  cases s
  · show Complex.exp (P.pos t) + z = pth E z t
    rw [G.eP]; exact exp_line (G.W.nL _ G.hz) _ _
  · show Complex.exp (A.pos t) + z = pth E' z t
    rw [G.eA]; exact exp_line (G.W.nR _ G.hz) _ _

/-- A lift of a ray in the closed band. -/
structure Lft (G : Pln k E E' S δ A P s₀ s₁ t₀ t₁ l z u) (s : Side) (b : ℝ → ℂ) : Prop where
  cont : Continuous b
  val : ∀ r, Complex.exp (b r) + z = G.ray s r
  up : ∀ r, b r ∉ upSet P.pos
  dn : ∀ r, b r ∉ downSet A.pos
  top : Tendsto (Complex.re ∘ b) atTop atTop
  bot : ∀ᶠ r in atBot, b r ∈ points l.dom
  fol : ∀ r t, Mat (G.ray s) (G.wall s) r t → ∃ F : Ici r ≃o Ici t, ∀ r' : Ici r, b r' = G.own s (F r')

/-- The own line does not run along the other one, in no copy. -/
theorem run_off {f : ℝ → ℂ} {t : ℝ} (n : ℤ) (h : ∀ r ≥ t, f r ∈ range (line (E' z) n)) (hf : ∃ n', f = line (E z) n') : False := by
  obtain ⟨n', rfl⟩ := hf
  refine G.W.sw.noRun G.hz G.hz _ (N29_11Fin.properLine (G.W.nL _ G.hz) n').cont (N29_11Fin.prj_line (G.W.nL _ G.hz) n' _) n t (t + 1) (by linarith) ?_
  rintro _ ⟨r, hr, rfl⟩; exact h r hr.1

theorem run_off' {f : ℝ → ℂ} {t : ℝ} (n : ℤ) (h : ∀ r ≥ t, f r ∈ range (line (E z) n)) (hf : ∃ n', f = line (E' z) n') : False := by
  obtain ⟨n', rfl⟩ := hf
  refine G.W.noRun G.hz G.hz _ (N29_11Fin.properLine (G.W.nR _ G.hz) n').cont (N29_11Fin.prj_line (G.W.nR _ G.hz) n' _) n t (t + 1) (by linarith) ?_
  rintro _ ⟨r, hr, rfl⟩; exact h r hr.1

/-- A tail of a copy of the own line in the closed band is on the own line. -/
theorem pin (s : Side) {t : ℝ} {n : ℤ} (h : ∀ r ≥ t, G.own s r + turn n ∉ upSet P.pos ∧ G.own s r + turn n ∉ downSet A.pos) : n = 0 := by
  have hz := G.hz
  obtain ⟨l1, l2, l3⟩ := G.low
  have hon : ∀ {f : ℝ → ℂ}, ProperLine f → ∀ {p : ℂ}, p ∉ upSet f → p ∉ downSet f → p ∈ range f := fun hf p h1 h2 => by
    by_contra h3
    exact (hf.sides'.2.2.2.1.ge (show p ∈ (range _)ᶜ from h3)).elim h1 h2
  cases s
  · have nE := G.W.nL _ hz
    have e : ∀ r, G.own .left r + turn n = line (E z) n r := fun r => by
      show P.pos r + turn n = _
      rw [G.eP, ← N31_6Fin.line_turn, zero_add]
    have pn := N29_11Fin.properLine nE n
    have hub := G.W.hub hz
    rcases lt_trichotomy n 0 with hn | hn | hn
    · refine (G.run_off (f := line (E z) n) (t := t) (-δ) (fun r hr => ?_) ⟨n, rfl⟩).elim
      rw [← G.eA]
      have h1 := (h r hr).2; rw [e] at h1
      refine hon G.str.la (fun h2 => ?_) h1
      have h3 := N29_11Fin.up_sub pn G.str.la ((hub.down_le (show n ≤ -1 by omega)).trans l1) h2
      exact (range_notMem_sides pn r).1 h3
    · exact hn
    · refine (G.run_off (f := line (E z) n) (t := t) (-δ + 1) (fun r hr => ?_) ⟨n, rfl⟩).elim
      have h1 := (h r hr).1; rw [e] at h1
      have p' := N29_11Fin.properLine (G.W.nR _ hz) (-δ + 1)
      refine hon p' (fun h2 => h1 (N29_11Fin.up_sub G.str.lc p' l3 h2)) fun h2 => ?_
      have h3 := (G.alt (-δ + 1)).1
      rw [show -δ + 1 + δ = 1 by ring] at h3
      exact (range_notMem_sides pn r).2 (hub.down_le (show (1 : ℤ) ≤ n by omega) (h3 h2))
  · have nE' := G.W.nR _ hz
    have e : ∀ r, G.own .right r + turn n = line (E' z) (-δ + n) r := fun r => by
      show A.pos r + turn n = _
      rw [G.eA, ← N31_6Fin.line_turn]
    have pn := N29_11Fin.properLine nE' (-δ + n)
    have hub := G.W.sw.hub hz
    rcases lt_trichotomy n 0 with hn | hn | hn
    · refine (G.run_off' (f := line (E' z) (-δ + n)) (t := t) (-1) (fun r hr => ?_) ⟨_, rfl⟩).elim
      have h1 := (h r hr).2; rw [e] at h1
      have p' := N29_11Fin.properLine (G.W.nL _ hz) (-1)
      refine hon p' (fun h2 => ?_) fun h2 => h1 (l1 h2)
      have h3 := (G.alt (-δ - 1)).1
      rw [show -δ - 1 + δ = -1 by ring] at h3
      exact (range_notMem_sides pn r).1 (N29_11Fin.up_sub pn p' ((hub.down_le (show -δ + n ≤ -δ - 1 by omega)).trans h3) h2)
    · exact hn
    · refine (G.run_off' (f := line (E' z) (-δ + n)) (t := t) 0 (fun r hr => ?_) ⟨_, rfl⟩).elim
      have h1 := (h r hr).1; rw [e] at h1
      rw [← G.eP]
      refine hon G.str.lc h1 fun h2 => ?_
      exact (range_notMem_sides pn r).2 (hub.down_le (show -δ + 1 ≤ -δ + n by omega) (l3 h2))

/-- **The rays from the mark in the closed band.** -/
theorem lift (s : Side) : ∃ b, G.Lft s b := by
  have hD : IsOpen (points l.dom) := l.dom.isOpen
  obtain ⟨α, hα, e⟩ := G.um
  have key : ∀ b : ℝ → ℂ, Continuous b → prj z b = G.ray s → (∀ r, b r ∉ downSet A.pos) → (∀ r, b r ∉ upSet P.pos) →
      Tendsto (Complex.re ∘ b) atTop atTop → G.Lft s b := fun b h1 h2 h4 h5 h6 => by
    have hv : ∀ r, Complex.exp (b r) + z = G.ray s r := fun r => congrFun h2 r
    refine ⟨h1, hv, h5, h4, h6, ?_, fun r t hM => ?_⟩
    · have hO := (N32_1Fin.open_shift z _ hD).mem_nhds ⟨α, hα, e⟩
      filter_upwards [(G.ridge s).bot.eventually hO] with r ⟨w, hw, h⟩
      have h : Complex.exp w + z = G.ray s r := h
      rwa [G.one_copy (G.dom_gap hw) (h5 r) (h4 r) (add_right_cancel ((hv r).trans h.symm))]
    · obtain ⟨F, hF⟩ := hM
      have : PreconnectedSpace (Ici r) := Subtype.preconnectedSpace isPreconnected_Ici
      obtain ⟨n, hn⟩ := lifts_differ (f := fun r' : Ici r => b r') (g := fun r' : Ici r => G.own s (F r')) (h1.comp continuous_subtype_val)
        ((G.line_own s).cont.comp (continuous_subtype_val.comp F.continuous))
        (fun r' => add_right_cancel ((hv r').trans ((hF r').symm.trans (G.exp_own s _).symm))) ⟨r, self_mem_Ici⟩
      have h0 : n = 0 := G.pin s (t := t) fun r' hr' => by
        have := hn (F.symm ⟨r', hr'⟩)
        rw [F.apply_symm_apply] at this
        rw [← this]; exact ⟨h5 _, h4 _⟩
      exact ⟨F, fun r' => by rw [hn r', h0, turn_zero, add_zero]⟩
  cases s
  · obtain ⟨b, -, h1, h2, -, h4, h5, h6⟩ := N48_4Fin.ray_up (m := -1) G.W G.hu G.hz G.ne G.alt hD
      (by rw [show -1 + 1 - δ = -δ by ring, show (-1 : ℤ) + 1 = 0 by ring, ← G.eA, ← G.eP]; exact G.dom_gap) hα e
    rw [show (-1 : ℤ) + 1 = 0 by ring, ← G.eP] at h5
    rw [show -1 + 1 - δ = -δ by ring, ← G.eA] at h4
    exact ⟨b, key b h1 h2 h4 h5 h6⟩
  · obtain ⟨b, -, h1, h2, -, h4, h5, h6⟩ := N48_4Fin.ray_dn (m := -δ) G.W.sw G.hu G.hz G.ne (alt_symm G.alt) hD
      (by rw [show -δ + 1 - (1 - δ) = 0 by ring, ← G.eA, ← G.eP]; exact G.dom_gap) hα e
    rw [show -δ + 1 - (1 - δ) = 0 by ring, ← G.eP] at h5
    rw [← G.eA] at h4
    exact ⟨b, key b h1 h2 h4 h5 h6⟩

end Pln
end IGBlueprint.Lib.N53_1Fin
