import IGBlueprint.Lib.N63_5FinLne
import IGBlueprint.Lib.N50_2FinBlo
import IGBlueprint.Lib.N50_2FinCvh
import IGBlueprint.Lib.N48_1FinClean
import IGBlueprint.Lib.N48_4FinRay

/-!
# Node 63.5: the upper disk of a clean host in the logarithmic plane of the first label

`Lg`: the two walls of the upper disk as lines in the logarithmic plane about the first label, and the cell of the disk. `Lg.back`: a point between
the two lines whose image is in the closed upper disk is in the closed cell (since each closed wall of a clean disk is visited once).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N63_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2 IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl
open IGBlueprint.Lib.N28_4Fin (Nice pos crv Ridge ck ck_strictMono ck_mem exists_ck run_ck sd plaw)
open IGBlueprint.Lib.N29_11Fin (line prj Alt)
open IGBlueprint.Lib.N29_8Geo (il il_mem lt_il il_lt)
open IGBlueprint.Lib.N32_1Fin (World pth alt_symm)
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites sheet_pos)
open IGBlueprint.Lib.N50_2Fin (Mk hst Inp Every Rays Cln)
open InteractingSLE.WangWu (jordanIn jordanOut)

variable {d : Host}

/-- **The upper disk in the logarithmic plane.** -/
structure Lg (d : Host) (E E' : ℂ → PlaneRay) (S : Set ℂ) (δ : ℤ) (A P : Passage) (s₀ s₁ t₀ t₁ : ℝ) : Prop where
  W : World d.k E E' S
  hz : d.z ∈ S
  hu : d.u ∈ S
  ne : d.u ≠ d.z
  alt : Alt (E d.z) (E' d.z) δ
  H : Str A P
  eA : A.pos = line (E' d.z) (-δ)
  eP : P.pos = line (E d.z) 0
  C : Cell A.pos P.pos s₀ s₁ t₀ t₁
  dom : points d.C.dom = pk ⁻¹' jordanIn (loop A.pos P.pos s₀ s₁ t₀ t₁)
  cpt : IsCompact (closure (points d.C.dom))
  inj : InjOn (fun w => Complex.exp w + d.z) (Gap A.pos P.pos)
  um : d.u - d.z ∈ d.C.physical
  val : d.C.valid
  wal : d.C.walls A.packedLine P.packedLine
  wL : planeBranch d.z (d.b.walls d.i).1 = crv (pth E d.z) d.z
  wR : planeBranch d.z (d.b.walls d.i).2 = crv (pth E' d.z) d.z
  aL : d.b.arm d.j .right = crv (pth E d.u) d.u
  aR : d.b.arm d.j .left = crv (pth E' d.u) d.u
  clean : d.C.cleanUpper d.k d.z (d.b.walls d.i)

theorem lg_of {q : ℕ → ℂ} {L R : ℕ → Ray} {a b : ℕ} (M : Mk d q L R a b) (eL : L b = d.b.ray d.j .right) (eR : R b = d.b.ray d.j .left)
    (h2K : 2 < d.k) (hc : d.clean) (T : N50_2Fin.Site d) : ∃ E E' S δ A P s₀ s₁ t₀ t₁, Lg d E E' S δ A P s₀ s₁ t₀ t₁ := by
  obtain ⟨E, E', W, F, hE, hE'⟩ := M.geo.world
  have hu : d.u ∈ range q := M.u ▸ mem_range_self b
  have hz : d.z ∈ range q := M.z ▸ mem_range_self a
  obtain ⟨n, hn⟩ := hE a
  obtain ⟨m, hm⟩ := hE' a
  have nE := W.nL _ hz
  have nE' := W.nR _ hz
  have hwl : d.b.walls d.i = ((E d.z).sequence, ((E' d.z).addIndex (m - n)).sequence) := by
    rw [← M.wz, hn, hm, M.z, N34_5Fin.wls_eq nE]
  obtain ⟨δ, hδ⟩ := W.alt _ hz
  have hat := hc.2.1
  have hmn : m - n = -δ := N34_5Fin.rel_index W M.sites.dy F hz hδ hwl (fun h => absurd h2K (not_lt.2 h))
    (fun h => by have := M.geo.many h a .right; rwa [M.wz, M.z] at this) hat
  set A := (incidentPair d.k (d.b.walls d.i) .right).1 with hA
  set P := (incidentPair d.k (d.b.walls d.i) .right).2 with hP
  have eA : A.pos = line (E' d.z) (-δ) := by
    have := sheet_pos nE' (Seed.flow d.k 0 0) (-π / 2) (m - n) 0
    rw [add_zero, hmn] at this
    rw [hA, hwl, hmn]; exact this
  have eP : P.pos = line (E d.z) 0 := by
    have := sheet_pos nE (Seed.flow d.k 0 0) (π / 2) 0 0
    rw [N26_1Fin.addIndex_zero, add_zero] at this
    rw [hP, hwl]; exact this
  have b1 : Below A.pos P.pos := by
    rw [eA, eP]
    have h := (hδ (-δ)).1
    rw [neg_add_cancel] at h
    exact ⟨h, N29_11Fin.up_sub (N29_11Fin.properLine nE' _) (N29_11Fin.properLine nE _) h⟩
  have b2 : Below P.pos (deck 1 ∘ A.pos) := by
    have e1 : deck 1 ∘ A.pos = line (E' d.z) (-δ + 1) := by rw [eA]; funext t; exact (N29_11Fin.line_add (E' d.z) (-δ) 1 t).symm
    rw [e1, eP]
    have h := (hδ (-δ)).2
    rw [neg_add_cancel] at h
    exact ⟨h, N29_11Fin.up_sub (N29_11Fin.properLine nE _) (N29_11Fin.properLine nE' _) h⟩
  have hS : Str A P := by
    refine ⟨eA ▸ N29_11Fin.properLine nE' _, eP ▸ N29_11Fin.properLine nE _, b1, b2, ?_, ?_⟩
    · rw [eA, eP]
      exact fun u v huv h => W.noRun hz hz _ (N29_11Fin.properLine nE' _).cont (N29_11Fin.prj_line nE' _ _) 0 u v huv h
    · rw [eA, eP]
      exact fun u v huv h => W.sw.noRun hz hz _ (N29_11Fin.properLine nE 0).cont (N29_11Fin.prj_line nE 0 _) _ u v huv h
  obtain ⟨s₀, s₁, t₀, t₁, C⟩ := hS.cof hat.1
  have many := M.geo.many h2K a .right
  rw [M.wz, M.z] at many
  obtain ⟨i, hi⟩ := hE b
  obtain ⟨i', hi'⟩ := hE' b
  have hdom : points d.C.dom = pk ⁻¹' jordanIn (loop A.pos P.pos s₀ s₁ t₀ t₁) := by
    have h1 : pt '' (pk '' points d.C.dom) = pt '' jordanIn (loop A.pos P.pos s₀ s₁ t₀ t₁) := by rw [← C.room, image_image]; rfl
    rw [← OnePoint.coe_injective.image_injective h1, preimage_image_eq _ pk_injective]
  refine ⟨E, E', range q, δ, A, P, s₀, s₁, t₀, t₁, W, hz, hu, fun e => hc.1.ne (congrArg d.c.through e.symm), hδ, hS, eA, eP, C.cell, hdom,
    T.cptC, many.1.injOn, T.u_mem, hat.1.1, hat.1.2.2, ?_, ?_, ?_, ?_, hc.2⟩
  · rw [hwl]
    have := N48_1Fin.branch_eq (z := d.z) nE 0
    rwa [N26_1Fin.addIndex_zero] at this
  · rw [hwl]; exact N48_1Fin.branch_eq nE' _
  · show planeBranch d.u (d.b.ray d.j .right) = _
    rw [← eL, hi, M.u]; exact N48_1Fin.branch_eq (W.nL _ hu) _
  · show planeBranch d.u (d.b.ray d.j .left) = _
    rw [← eR, hi', M.u]; exact N48_1Fin.branch_eq (W.nR _ hu) _

/-- A point of the closed half-plane is inside or on a closed ray. -/
theorem half_or {x : Sph} (hx : x ∈ closure half) : x ∈ half ∨ ∃ s : Side, x ∈ closure s.physicalRay := by
  rcases N5_2Fin.closure_half_cases' hx with h | rfl | ⟨r, rfl⟩
  · exact .inl h
  · exact .inr ⟨.right, N5_2Fin.pole_closure _⟩
  · rcases lt_trichotomy r 0 with h | rfl | h
    · exact .inr ⟨.left, subset_closure ⟨r, by show 0 < Side.left.sign * r; simp only [Side.sign]; linarith, rfl⟩⟩
    · exact .inr ⟨.right, N5_2Fin.pt_zero_closure _⟩
    · exact .inr ⟨.right, subset_closure ⟨r, by show 0 < Side.right.sign * r; simp only [Side.sign]; linarith, rfl⟩⟩

/-- A point which is visited once by a ray has one time. -/
theorem once_of {x : ℝ → ℂ} {v p : ℂ} (h : Ridge x v) (hp : (crv x v).visits (pt p) = 1) {s t : ℝ} (hs : x s = p) (ht : x t = p) : s = t := by
  rw [Curve.visits, encard_eq_one] at hp
  obtain ⟨r, hr⟩ := hp
  have key : ∀ {s : ℝ}, x s = p → ck h s = r := fun {s} hs => by
    have : ck h s ∈ (crv x v).times (pt p) := ⟨Ioo_subset_Icc_self (ck_mem h s), by rw [run_ck, hs]⟩
    rwa [hr] at this
  exact (ck_strictMono h).injective ((key hs).trans (key ht).symm)

namespace Lg
variable {E E' : ℂ → PlaneRay} {S : Set ℂ} {δ : ℤ} {A P : Passage} {s₀ s₁ t₀ t₁ : ℝ} (G : Lg d E E' S δ A P s₀ s₁ t₀ t₁)
include G

theorem expA (t : ℝ) : Complex.exp (A.pos t) + d.z = pth E' d.z t := by
  rw [G.eA]; exact N31_6Fin.exp_line (G.W.nR _ G.hz) _ _
theorem expP (t : ℝ) : Complex.exp (P.pos t) + d.z = pth E d.z t := by
  rw [G.eP]; exact N31_6Fin.exp_line (G.W.nL _ G.hz) _ _

theorem win : points (d.C.window d.z) = (fun w => Complex.exp w + d.z) '' (pk ⁻¹' jordanIn (loop A.pos P.pos s₀ s₁ t₀ t₁)) := by
  rw [N34_5FinPrj.points_window, ← G.dom, Lens.physical, image_image]

theorem gap : pk ⁻¹' jordanIn (loop A.pos P.pos s₀ s₁ t₀ t₁) ⊆ Gap A.pos P.pos := fun w hw =>
  pk_image_iff.1 (G.C.inside_gap G.H.la G.H.lc G.H.h1 hw)

/-- A point between the two lines is a limit of inner points. -/
theorem band_cl {v : ℂ} (hu : v ∉ upSet P.pos) (hd : v ∉ downSet A.pos) : v ∈ closure (Gap A.pos P.pos) := by
  -- a point of a line which is not on the other one
  have ka : ∀ x : ℝ, A.pos x ∉ range P.pos → A.pos x ∈ closure (Gap A.pos P.pos) := fun x hx => by
    have h1 := (G.H.la.subset_closure_sides ⟨x, rfl⟩).1
    have h2 : A.pos x ∈ downSet P.pos := ((G.H.lc.sides'.2.2.2.1.ge (show A.pos x ∈ (range P.pos)ᶜ from hx)).resolve_left (G.H.h1.down G.H.la x))
    refine mem_closure_iff.2 fun O hO hxO => ?_
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 h1 _ (hO.inter G.H.lc.sides.2.1) ⟨hxO, h2⟩
    exact ⟨y, hy.1, hy', hy.2⟩
  have kp : ∀ x : ℝ, P.pos x ∉ range A.pos → P.pos x ∈ closure (Gap A.pos P.pos) := fun x hx => by
    have h1 := (G.H.lc.subset_closure_sides ⟨x, rfl⟩).2
    have h2 : P.pos x ∈ upSet A.pos := ((G.H.la.sides'.2.2.2.1.ge (show P.pos x ∈ (range A.pos)ᶜ from hx)).resolve_right (G.H.h1.up G.H.lc x))
    refine mem_closure_iff.2 fun O hO hxO => ?_
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 h1 _ (hO.inter G.H.la.sides.1) ⟨hxO, h2⟩
    exact ⟨y, hy.1, hy.2, hy'⟩
  by_cases ha : v ∈ range A.pos
  · obtain ⟨x, rfl⟩ := ha
    refine mem_closure_iff.2 fun O hO hxO => ?_
    obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.1 (hO.preimage G.H.la.cont) x hxO
    have h1 := G.H.na x (x + ε / 2) (by linarith)
    rw [not_subset] at h1
    obtain ⟨_, ⟨y, hy, rfl⟩, hn⟩ := h1
    have h2 : A.pos y ∈ O := hB (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
    exact mem_closure_iff.1 (ka y hn) O hO h2
  by_cases hc : v ∈ range P.pos
  · obtain ⟨x, rfl⟩ := hc; exact kp x ha
  exact subset_closure ⟨(G.H.la.sides'.2.2.2.1.ge (show v ∈ (range A.pos)ᶜ from ha)).resolve_right hd,
    (G.H.lc.sides'.2.2.2.1.ge (show v ∈ (range P.pos)ᶜ from hc)).resolve_left hu⟩

/-- The chart on a closed shore, in the logarithmic plane. -/
theorem shore_gen {Q : ℝ → ℂ} {x₀ x₁ : ℝ} {s : Side} (hQ : ProperLine Q) (hsub : Icc x₀ x₁ ⊆ Icc (0 : ℝ) 1)
    (hb : bank d.C.chart s = pt '' (lineArc Q '' Ioo x₀ x₁)) {x : Sph} (hx : x ∈ closure s.physicalRay) :
    ∃ σ ∈ Icc x₀ x₁, σ ∈ Ioo (0 : ℝ) 1 ∧ d.C.chart x = pt (lineArc Q σ) ∧ d.inC x = pt (Complex.exp (Q (lt σ)) + d.z) ∧
      (x ∈ s.physicalRay → σ ∈ Ioo x₀ x₁) := by
  have hc : x ∈ closure half := N5_2Fin.ray_closure_half s hx
  have h1 : d.C.chart x ∈ closure (bank d.C.chart s) :=
    (G.val.2.2.1.mono (N5_2Fin.ray_closure_half s)).image_closure ⟨x, hx, rfl⟩
  have h3 : IsClosed (pt '' (lineArc Q '' Icc x₀ x₁)) :=
    ((isCompact_Icc.image_of_continuousOn ((lineArc_continuousOn hQ).mono hsub)).image OnePoint.continuous_coe).isClosed
  have h4 : d.C.chart x ∈ pt '' (lineArc Q '' Icc x₀ x₁) := by
    refine closure_minimal ?_ h3 h1
    rw [hb]; exact image_mono (image_mono Ioo_subset_Icc_self)
  obtain ⟨e, -⟩ := N48_4Fin.lens_point G.val G.cpt hc
  have key : ∀ σ ∈ Icc x₀ x₁, pt (lineArc Q σ) = d.C.chart x → σ ∈ Ioo (0 : ℝ) 1 ∧ d.C.chart x = pt (lineArc Q σ) ∧
      d.inC x = pt (Complex.exp (Q (lt σ)) + d.z) := fun σ hσ he => by
    have h5 : σ ∈ Ioo (0 : ℝ) 1 := mem_Ioo_of_Diam (hsub hσ) (by
      have h6 : pt (lineArc Q σ) = pt (pk (unpack (d.C.chart x))) := he.trans e.symm
      rw [OnePoint.coe_injective h6]; exact pk_mem _)
    refine ⟨h5, he.symm, ?_⟩
    show d.C.chartAt d.z x = _
    rw [N50_2Fin.chart_cl G.val G.cpt d.z hc, ← he, lineArc_mid h5, unpack_pk]
  by_cases hr : x ∈ s.physicalRay
  · have h0 : d.C.chart x ∈ bank d.C.chart s := ⟨x, hr, rfl⟩
    rw [hb] at h0
    obtain ⟨_, ⟨σ, hσ, rfl⟩, he⟩ := h0
    obtain ⟨a1, a2, a3⟩ := key σ (Ioo_subset_Icc_self hσ) he
    exact ⟨σ, Ioo_subset_Icc_self hσ, a1, a2, a3, fun _ => hσ⟩
  · obtain ⟨_, ⟨σ, hσ, rfl⟩, he⟩ := h4
    obtain ⟨a1, a2, a3⟩ := key σ hσ he
    exact ⟨σ, hσ, a1, a2, a3, fun h => absurd h hr⟩

theorem inC_cont : ContinuousOn d.inC (closure half) := by
  have h1 : ContinuousOn (fun x => pt (Complex.exp (unpack (d.C.chart x)) + d.z)) (closure half) :=
    OnePoint.continuous_coe.comp_continuousOn ((Complex.continuous_exp.comp_continuousOn (N48_4Fin.lens_cont G.val G.cpt)).add continuousOn_const)
  exact h1.congr fun x hx => N50_2Fin.chart_cl G.val G.cpt d.z hx

theorem banks : bank d.C.chart .right = pt '' (lineArc A.pos '' Ioo s₀ s₁) ∧ bank d.C.chart .left = pt '' (lineArc P.pos '' Ioo t₀ t₁) :=
  N48_1Fin.banks_of G.H.la G.H.lc G.H.h1 G.val G.wal G.C G.dom

/-- **The closed disk has one copy between the two lines.** -/
theorem back {v : ℂ} (hu : v ∉ upSet P.pos) (hd : v ∉ downSet A.pos) (h : pt (Complex.exp v + d.z) ∈ closure (onSphere (d.C.window d.z))) :
    pk v ∈ closure (jordanIn (loop A.pos P.pos s₀ s₁ t₀ t₁)) := by
  set J := jordanIn (loop A.pos P.pos s₀ s₁ t₀ t₁) with hJ
  by_contra hn
  have hU : IsOpen {w | pk w ∉ closure J} := isClosed_closure.isOpen_compl.preimage continuous_pk
  have hso : IsOpenMap fun w : ℂ => Complex.exp w + d.z := N32_1Fin.open_shift d.z
  -- the point is not inside
  have hin : Complex.exp v + d.z ∉ points (d.C.window d.z) := fun hw => by
    have hO : IsOpen ({w | pk w ∉ closure J} ∩ (fun w : ℂ => Complex.exp w + d.z) ⁻¹' points (d.C.window d.z)) :=
      hU.inter ((d.C.window d.z).isOpen.preimage (by fun_prop))
    obtain ⟨w, ⟨w1, w2⟩, w3⟩ := mem_closure_iff.1 (G.band_cl hu hd) _ hO ⟨hn, hw⟩
    rw [mem_preimage, G.win] at w2
    obtain ⟨w', hw', e⟩ := w2
    have := G.inj (G.gap hw') w3 e
    exact w1 (subset_closure (this ▸ hw'))
  -- so it is on one of the two lines
  have hl : v ∈ range A.pos ∨ v ∈ range P.pos := by
    by_contra hl
    push Not at hl
    have hG : v ∈ Gap A.pos P.pos := ⟨(G.H.la.sides'.2.2.2.1.ge (show v ∈ (range A.pos)ᶜ from hl.1)).resolve_right hd,
      (G.H.lc.sides'.2.2.2.1.ge (show v ∈ (range P.pos)ᶜ from hl.2)).resolve_left hu⟩
    have hGo : IsOpen (Gap A.pos P.pos) := G.H.la.sides.1.inter G.H.lc.sides.2.1
    have h1 : IsOpen (pt '' ((fun w : ℂ => Complex.exp w + d.z) '' (Gap A.pos P.pos ∩ {w | pk w ∉ closure J}))) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ (hso _ (hGo.inter hU))
    obtain ⟨_, ⟨_, ⟨w, ⟨w1, w2⟩, rfl⟩, rfl⟩, w3⟩ := mem_closure_iff.1 h _ h1 ⟨_, ⟨v, ⟨hG, hn⟩, rfl⟩, rfl⟩
    obtain ⟨_, w3, e⟩ := w3
    rw [OnePoint.coe_injective e, G.win] at w3
    obtain ⟨w', hw', e'⟩ := w3
    have := G.inj (G.gap hw') w1 e'
    exact w2 (subset_closure (this ▸ hw'))
  -- it is a point of a closed wall
  obtain ⟨-, -, -, hcl⟩ := G.clean
  obtain ⟨bR, bL⟩ := G.banks
  obtain ⟨x, hx, ex⟩ : pt (Complex.exp v + d.z) ∈ d.inC '' closure half := by
    refine closure_minimal ?_ (isClosed_closure.isCompact.image_of_continuousOn G.inC_cont).isClosed h
    show pt '' points (d.C.window d.z) ⊆ _
    rw [← N34_5FinPrj.img_window G.val]; exact image_mono subset_closure
  rcases half_or hx with hh | ⟨s, hs⟩
  · refine hin ?_
    have h1 : pt (Complex.exp v + d.z) ∈ pt '' points (d.C.window d.z) := by
      rw [← N34_5FinPrj.img_window G.val, ← ex]; exact ⟨x, hh, rfl⟩
    obtain ⟨w, hw, e⟩ := h1
    rwa [← OnePoint.coe_injective e]
  -- the wall of the same ray
  have hv0 : ∀ {Q : ℝ → ℂ} {t : ℝ}, v = Q t → pk v = lineArc Q (il t) := fun {Q t} e => by rw [lineArc_mid (il_mem t), lt_il, e]
  have hR : x ∈ closure Side.right.physicalRay → v ∈ range A.pos → False := by
    rintro hs ⟨t, rfl⟩
    obtain ⟨σ, hσ, hσ', -, e2, -⟩ := G.shore_gen G.H.la G.C.sIcc bR hs
    have h1 := (hcl .right).1 _ ⟨x, hs, rfl⟩
    have h2 : (planeBranch d.z (d.b.walls d.i).2).visits (d.C.chartAt d.z x) = 1 := h1
    have e3 : d.C.chartAt d.z x = pt (Complex.exp (A.pos t) + d.z) := ex
    rw [e3, G.wR, G.expA] at h2
    have h3 : pth E' d.z (lt σ) = pth E' d.z t := by
      rw [← G.expA, ← G.expA]; exact OnePoint.coe_injective (e2.symm.trans ex)
    have h4 := once_of (G.W.sw.ridge G.hz) h2 h3 rfl
    refine hn ?_
    rw [hv0 rfl, ← h4, hJ, InteractingSLE.WangWu.closure_jordanIn (G.H.jor G.C), il_lt hσ']
    exact .inr (.inl ⟨σ, hσ, rfl⟩)
  have hL : x ∈ closure Side.left.physicalRay → v ∈ range P.pos → False := by
    rintro hs ⟨t, rfl⟩
    obtain ⟨σ, hσ, hσ', -, e2, -⟩ := G.shore_gen G.H.lc G.C.tIcc bL hs
    have h1 := (hcl .left).1 _ ⟨x, hs, rfl⟩
    have h2 : (planeBranch d.z (d.b.walls d.i).1).visits (d.C.chartAt d.z x) = 1 := h1
    have e3 : d.C.chartAt d.z x = pt (Complex.exp (P.pos t) + d.z) := ex
    rw [e3, G.wL, G.expP] at h2
    have h3 : pth E d.z (lt σ) = pth E d.z t := by
      rw [← G.expP, ← G.expP]; exact OnePoint.coe_injective (e2.symm.trans ex)
    have h4 := once_of (G.W.ridge G.hz) h2 h3 rfl
    refine hn ?_
    rw [hv0 rfl, ← h4, hJ, InteractingSLE.WangWu.closure_jordanIn (G.H.jor G.C), il_lt hσ']
    exact .inr (.inr ⟨σ, hσ, rfl⟩)
  -- the wall of the other ray
  have hends : ∀ {s : Side}, x ∈ closure s.physicalRay → x ∉ s.physicalRay → ∀ s' : Side, x ∈ closure s'.physicalRay := by
    intro s hs hn s'
    have h1 : closure s.physicalRay ⊆ insert pole (insert (pt 0) s.physicalRay) := by
      refine closure_minimal (fun y hy => .inr (.inr hy)) ?_
      have h2 : insert pole (insert (pt 0) s.physicalRay) = insert pole (pt '' {w : ℂ | w.im = 0 ∧ 0 ≤ s.sign * w.re}) := by
        congr 1; ext y; constructor
        · rintro (rfl | ⟨r, hr, rfl⟩)
          · exact ⟨0, by simp, rfl⟩
          · exact ⟨r, ⟨Complex.ofReal_im r, by rw [Complex.ofReal_re]; exact le_of_lt hr⟩, rfl⟩
        · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
          have e : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [h1])
          rcases h2.eq_or_lt with h3 | h3
          · left
            have h4 : w.re = 0 := (mul_eq_zero.1 h3.symm).resolve_left (by cases s <;> simp [Side.sign])
            rw [e, h4]; simp
          · right; exact ⟨w.re, h3, congrArg pt e.symm⟩
      rw [h2]
      exact N5_2Fin.isClosed_insert_pole ((isClosed_eq Complex.continuous_im continuous_const).inter
        (isClosed_le continuous_const (continuous_const.mul Complex.continuous_re)))
    rcases h1 hs with rfl | rfl | h2
    · exact N5_2Fin.pole_closure s'
    · exact N5_2Fin.pt_zero_closure s'
    · exact absurd h2 hn
  have hvA : ∀ t, pt (Complex.exp (A.pos t) + d.z) ∈ (planeBranch d.z (d.b.walls d.i).2).trace := fun t => by
    rw [G.wR, G.expA, ← run_ck (G.W.sw.ridge G.hz)]; exact ⟨_, Ioo_subset_Icc_self (ck_mem _ _), rfl⟩
  have hvP : ∀ t, pt (Complex.exp (P.pos t) + d.z) ∈ (planeBranch d.z (d.b.walls d.i).1).trace := fun t => by
    rw [G.wL, G.expP, ← run_ck (G.W.ridge G.hz)]; exact ⟨_, Ioo_subset_Icc_self (ck_mem _ _), rfl⟩
  rcases hl with hA | hP
  · rcases s with _ | _
    · by_cases hr : x ∈ Side.left.physicalRay
      · obtain ⟨t, rfl⟩ := hA
        exact disjoint_left.1 (hcl .left).2 ⟨x, hr, ex⟩ (hvA t)
      · exact hR (hends hs hr .right) hA
    · exact hR hs hA
  · rcases s with _ | _
    · exact hL hs hP
    · by_cases hr : x ∈ Side.right.physicalRay
      · obtain ⟨t, rfl⟩ := hP
        exact disjoint_left.1 (hcl .right).2 ⟨x, hr, ex⟩ (hvP t)
      · exact hL (hends hs hr .left) hP

end Lg

end IGBlueprint.Lib.N63_5Fin
