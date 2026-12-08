import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Order.Lattice.Nat

/-- The first `n` positive vertex labels of the linear Jaco graph. -/
abbrev KokDomPath.Vertex (n : ℕ) := ↑(Finset.Icc 1 n)

/-- Entry `i` records the right endpoint of vertex `i`; entry zero is unused. -/
def KokDomPath.endpointTable : ℕ → Array ℕ
  | 0 => Array.empty.push 0
  | i + 1 =>
    let earlier := endpointTable i
    let indegree := ((Finset.range (i + 1)).filter fun j =>
      1 ≤ j ∧ i + 1 ≤ earlier[j]!).card
    earlier.push (2 * (i + 1) - indegree)

/-- The untruncated right endpoint `2i - dᵢ` determined by the earlier neighbors. -/
def KokDomPath.rightEndpoint (i : ℕ) : ℕ := (endpointTable i).back!

/-- Undirected adjacency on the retained vertex labels. -/
def KokDomPath.jaco (n : ℕ) : SimpleGraph (Vertex n) where
  Adj a b := (a.1 < b.1 ∧ b.1 ≤ rightEndpoint a.1) ∨
    (b.1 < a.1 ∧ a.1 ≤ rightEndpoint b.1)
  symm := ⟨fun _ _ h => h.elim Or.inr Or.inl⟩
  loopless := ⟨fun _ h => h.elim (fun h => Nat.lt_irrefl _ h.1)
    (fun h => Nat.lt_irrefl _ h.1)⟩

/-- A set dominates if every vertex belongs to it or has a neighbor in it. -/
def KokDomPath.Dominates {V : Type} (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ v, v ∈ D ∨ ∃ d ∈ D, G.Adj v d

/-- A minimum dominating set has least cardinality among dominating sets. -/
def KokDomPath.IsMinimumDominating {V : Type} (G : SimpleGraph V)
    (D : Finset V) : Prop :=
  Dominates G D ∧ ∀ E : Finset V, Dominates G E → D.card ≤ E.card

/-- The indices at which the path visits a member of the proposed shared set. -/
def KokDomPath.positions {n : ℕ} {u v : Vertex n} (w : (jaco n).Walk u v)
    (D : Finset (Vertex n)) : Finset (Fin (w.length + 1)) :=
  Finset.univ.filter fun i => w.getVert i ∈ D

/-- The shared minimum-set property of Observation 2.7 on a simple endpoint path. -/
def KokDomPath.IsDomPath (n : ℕ) (h : 1 ≤ n)
    (w : (jaco n).Walk ⟨1, by simp [h]⟩ ⟨n, by simp [h]⟩) : Prop :=
  w.IsPath ∧ ∃ D : Finset (Vertex n), D ⊆ w.support.toFinset ∧
    IsMinimumDominating (SimpleGraph.pathGraph (w.length + 1)) (positions w D) ∧
    IsMinimumDominating (jaco n) D

/-- The existential consequence of Kok's Conjecture 2.9 in arXiv:2507.16500v1. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (h : 1 ≤ n),
    ∃ w : (KokDomPath.jaco n).Walk ⟨1, by simp [h]⟩ ⟨n, by simp [h]⟩,
      KokDomPath.IsDomPath n h w ∧ w.length ≤ (KokDomPath.jaco n).diam + 1
