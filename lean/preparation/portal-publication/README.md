# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Cantone–Doignon–Giarlotta–Watson Problem 4.7 on shrinkable subsets of affine convex geometries

## Original statement

    Let $Z$ be a nonempty finite set of points in a real affine space, with convex geometry given by $\operatorname{cl}_Z(A)=Z\cap\operatorname{conv}(A)$ for $A\subseteq Z$. A subset $S\subseteq Z$ is *shrinkable* if $|S|\ge 2$ and it is a fiber of a resolution giving this geometry whose base has at least two points.
    
    Prove that $S$ is shrinkable if and only if $1<|S|<|Z|$ and the following two conditions hold for every $r\in Z$ and every inclusion-minimal $C\subseteq Z\setminus\{r\}$ with $r\in\operatorname{conv}(C)$.
    
    1. If $r\in S$, then $C\subseteq S$.
    2. If $r\notin S$ and $C\cap S\ne\varnothing$, then $C\cap S=\{s\}$ for some $s$, and $r\in\operatorname{conv}\bigl((C\setminus\{s\})\cup\{t\}\bigr)$ for every $t\in S$.

## Source or original work

    Domenico Cantone, Jean-Paul Doignon, Alfio Giarlotta, Stephen Watson, Resolutions of Convex Geometries, arXiv:2103.01581v1 (2 March 2021). §4.1, Problem 4.7, p. 20. The authors explicitly leave it unsolved on p. 23.

## Definitions and assumptions

    Use the resolution of Definition 3.1. It consists of a surjection $\pi:Z\to B$ onto a finite base and convex geometries on $B$ and each fiber $Y_b=\pi^{-1}(\{b\})$. In the resolution, a subset $A\subseteq Z$ is closed exactly when $\pi(A)$ is closed in the base, each $A\cap Y_b$ for $b\in\pi(A)$ is closed in its fiber, and $Y_b\subseteq A$ whenever $b\in\pi(A)$ belongs to the base closure of $\pi(A)\setminus\{b\}$. Here $\operatorname{conv}$ denotes the ordinary real convex hull. The Lean formulation uses a real vector space as the ambient space. A finite point configuration lies in a finite-dimensional affine span.
