import IGBlueprint.Lib.N48_3FinUni
import IGBlueprint.Lib.N48_4FinRea
import IGBlueprint.Lib.N48_2FinRev
import IGBlueprint.Lib.N48_1FinLens
import IGBlueprint.Lib.N36_2FinLaw

/-!
# Node 48.3: the disks of the past of the mark `0`

`past_disk`: in the geometry of 34.4 each disk of the past at `0` has the data `Blk` and `Door` of node 48.4, and its boundary is visited after
the target. No ray of 34.5 is used.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function
open scoped Real

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2 IGBlueprint.Lib.N32_1Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N29_5Fin (Below below_of_down)
open IGBlueprint.Lib.N34_5Fin (Geo Sites wls wls_eq sheet_pos rel_index)
open IGBlueprint.Lib.N48_4Fin (Blk Door Str door exists_blk)
open IGBlueprint.Lib.N48_4Fin.Blk (Conv First)

local notation "I" => unitInterval

theorem below_of_alt {E E' : PlaneRay} (hE : Nice E) (hE' : Nice E') {d : ℤ} (h : Alt E E' d) :
    Below (line E 0) (line E' (1 - d)) ∧ Below (line E' (1 - d)) (deck 1 ∘ line E 0) := by
  have e1 : deck 1 ∘ line E 0 = line E 1 := by funext t; exact (line_add E 0 1 t).symm
  rw [e1]
  have h1 := (h (-d)).2
  have h2 := (h (1 - d)).1
  rw [show -d + d = 0 by ring, show -d + 1 = 1 - d by ring] at h1
  rw [show 1 - d + d = 1 by ring] at h2
  have p : ∀ {A : PlaneRay} (hA : Nice A) (i : ℤ), range (line A i) ⊆ closure (downSet (line A i)) := fun hA i x hx =>
    ((properLine hA i).sides'.2.2.2.2.2.2.2.2 hx).2
  exact ⟨below_of_down (properLine hE 0) (properLine hE' _) ((p hE 0).trans (closure_mono h1)),
    below_of_down (properLine hE' _) (properLine hE 1) ((p hE' _).trans (closure_mono h2))⟩

/-- **A disk of the past at the mark `0`.** -/
structure Pd (c : Contour) (l : Lens) (θ : I → ℝ) : Prop where
  blk : Blk c (l.chartAt 0 ∘ exchange) (points (l.window 0)) (l.lowerBlock 0 c) θ
  door : Door c (l.chartAt 0 ∘ exchange) θ
  area : c.atArea
  first : First c
  conv : Conv c
  fr : frontier (points (l.window 0)) ⊆ c.η '' Ici (c.through 0)

theorem Pd.uni {c : Contour} {l : Lens} {θ : I → ℝ} (h : Pd c l θ) {b : Curve} {Q : ℝ → ℝ} (K : N48_4Fin.Cho (l.lowerBlock 0 c) b Q) :
    N36_2Fin.Uni (l.lowerBlock 0 c) := uni_of_blk h.blk K h.door h.area h.first h.conv h.fr

theorem past_disk {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} (hS : Sites q u) (G : Geo k q L R c) (h2 : 2 < k) {i : ℕ}
    (hi : q i = 0) {l : Lens} (hl : l.atWalls k (wls (L i) (R i)) .left) : ∃ θ, Pd c l θ := by
  obtain ⟨E, E', W, F, hE, hE'⟩ := G.world
  have h0 : (0:ℂ) ∈ range q := ⟨i, hi⟩
  have hD := G.many h2 i .left
  have hDr := G.many h2 i .right
  rw [hi] at hD hDr
  obtain ⟨a, ha⟩ := hE i
  obtain ⟨b, hb⟩ := hE' i
  rw [hi] at ha hb
  have nE := W.nL 0 h0
  have nE' := W.nR 0 h0
  have hw : wls (L i) (R i) = ((E 0).sequence, ((E' 0).addIndex (b - a)).sequence) := by rw [ha, hb, wls_eq nE]
  rw [hw] at hl hD hDr
  obtain ⟨d, hd⟩ := W.alt 0 h0
  obtain ⟨w, hwr⟩ := N36_2Fin.fut_ex hS G i
  rw [hi] at hwr
  obtain ⟨lr, r1, -, -⟩ := hDr.2.1 _ ⟨w, hwr, rfl⟩
  have hn : b - a = -d := rel_index W hS.dy F h0 hd rfl (fun h => absurd h (not_le.2 h2)) (fun _ => hDr) r1
  rw [hn] at hl hD
  set dd : Walls := ((E 0).sequence, ((E' 0).addIndex (-d)).sequence) with hdd
  set A := (incidentPair k dd .left).1 with hA
  set P := (incidentPair k dd .left).2 with hP
  have eA : A.pos = line (E 0) 0 := by
    have := sheet_pos nE (sd k) (π / 2) 0 0
    rw [N26_1Fin.addIndex_zero, add_zero] at this
    exact this
  have eP : P.pos = line (E' 0) (0 + 1 - d) := by
    have := sheet_pos nE' (sd k) (-π / 2) (-d) 1
    rw [show 0 + 1 - d = -d + 1 by ring]
    exact this
  obtain ⟨b1, b2⟩ := below_of_alt nE nE' hd
  have hs : Str A P := by
    refine ⟨eA ▸ properLine nE 0, eP ▸ properLine nE' _, ?_, ?_, ?_, ?_⟩
    · rw [eA, eP, zero_add]; exact b1
    · rw [eA, eP, zero_add]; exact b2
    · rw [eA, eP]
      exact fun u v huv h => W.sw.noRun h0 h0 _ (properLine nE 0).cont (prj_line nE 0 0) _ u v huv h
    · rw [eA, eP]
      exact fun u v huv h => W.noRun h0 h0 _ (properLine nE' _).cont (prj_line nE' _ 0) 0 u v huv h
  have hA' := N36_2Fin.contour_area G
  have hm : ∀ t, c.η t = 0 ↔ t = c.through 0 := fun t => ⟨fun h => F.once 0 h0 t h, fun h => h ▸ F.thru.val 0 h0⟩
  obtain ⟨o1, o2, o3, o4⟩ := hD.2.2 l hl
  obtain ⟨θ, hB⟩ := exists_blk hA' hm hl.1.1 o1 o2.1 o4
  obtain ⟨s₀, s₁, t₀, t₁, hC⟩ := hs.cof hl.1
  have hG : points l.dom ⊆ upSet A.pos ∩ downSet P.pos := by
    obtain ⟨z, -, e⟩ := hl.1.2.1
    rw [e]; exact connectedComponentIn_subset _ _
  have ew : points (l.window 0) = Complex.exp '' points l.dom := N48_4Fin.win_zero l
  refine ⟨θ, hB, door W hS.dense.1 F h0 hd hs eA eP hl.1.1 o1 hG hC hB.cont fun t ht h => hB.ran t ht (ew ▸ h), hA',
    ⟨(hm _).2 rfl, fun t ht h => ht.ne ((hm t).1 h)⟩, fun t U hU a b x y ha hb h1 h2 h3 => N36_2Fin.uni hS G hU ha hb h1 h2 h3, ?_⟩
  intro y hy
  by_contra hn
  have e := N48_2Fin.left_eq G hS i
  rw [hi] at e
  have hO : IsOpen (points (c.openSide 0 .left)) := (c.openSide 0 .left).isOpen
  have hyO : y ∈ points (c.openSide 0 .left) := by rw [e]; exact hn
  obtain ⟨z, hz, hU⟩ := o3
  rw [hU] at hy
  obtain ⟨x, x1, x2⟩ := mem_closure_iff.1 hy.1 _ hO.connectedComponentIn (mem_connectedComponentIn hyO)
  rw [connectedComponentIn_eq x2, ← connectedComponentIn_eq x1] at hy
  exact hy.2 (by rw [hO.connectedComponentIn.interior_eq]; exact mem_connectedComponentIn hyO)

end IGBlueprint.Lib.N48_3Fin
